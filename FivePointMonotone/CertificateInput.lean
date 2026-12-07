import FivePointMonotone.Replay

namespace FivePointMonotone.OrderCertificate

open Lean

abbrev RankOrder := Array Nat

def decodeRanks (s : String) : RankOrder :=
  s.toList.toArray.map fun c => c.toNat - '0'.toNat

def decodeIndex (payload : String) : Except String (List RankOrder) :=
  return (← Lean.fromJson? (← Lean.Json.parse payload) : List String).map decodeRanks

def decodeBatch (payload : String) : Except String (Array Witness) :=
  Lean.Json.parse payload >>= Lean.fromJson?

namespace Wire

def array {α : Type} (f : α → String) (xs : Array α) : String :=
  "[" ++ String.intercalate "," (xs.toList.map f) ++ "]"

def opt {α : Type} (f : α → String) (a : Option α) : String :=
  (a.map f).getD "null"

def quoted (s : String) : String := (Json.str s).compress

def keyText (qs : List RankOrder) : String :=
  array (fun q => quoted (String.join (q.toList.map toString))) qs.toArray ++ "\r\n"

def model (m : Model) : String :=
  "{\"allowed\":" ++ array toString m.allowed ++
  ",\"three\":" ++ toString m.three ++ ",\"geometry\":" ++ toString m.geometry ++
  ",\"gramOnly\":" ++ toString m.gramOnly ++
  ",\"contactNumerator\":" ++ toString m.contactNumerator ++
  ",\"contactDenominator\":" ++ toString m.contactDenominator ++
  ",\"fixed\":" ++ opt (array toString) m.fixed ++
  ",\"strong\":" ++ opt toString m.strong ++ "}"

def claim (p : Claim) : String :=
  "{\"ranks\":" ++ array toString p.ranks ++ ",\"reversed\":" ++ toString p.reversed ++ "}"

def witness (w : Witness) : String :=
  "{\"name\":" ++ quoted w.name ++ ",\"model\":" ++ model w.model ++
  ",\"multipliers\":" ++ array (fun (i,k) => "[" ++ toString i ++ "," ++ toString k ++ "]")
    w.multipliers ++ ",\"claims\":" ++ array claim w.claims ++ "}"

def packetText (ws : Array Witness) : String := array witness ws ++ "\n"

/-- The two executable checks are input diagnostics only. They return
data, never propositions, checker booleans or a proof of a parser equation. -/
def readKeys (s : String) : Except String (List RankOrder) :=
  match decodeIndex s with
  | .error e => .error e
  | .ok qs => if keyText qs == s then .ok qs else .error "candidate bytes changed in round trip"

def readPacket (s : String) : Except String (Array Witness) :=
  match decodeBatch s with
  | .error e => .error e
  | .ok ws => if packetText ws == s then .ok ws else .error "witness bytes changed in round trip"

end Wire

section Quoting

private def quoteFastArray {α : Type} [ToExpr α] (xs : Array α) : Expr :=
  let elemTy := toTypeExpr α
  if xs.size ≤ 64 then
    mkApp2 (mkConst ``Array.mk [.zero]) elemTy (toExpr xs.toList)
  else
    let nBlocks := (xs.size + 63) / 64
    let blocks : List (List α) := (List.range nBlocks).map fun i =>
      (xs.extract (64 * i) (min xs.size (64 * (i + 1)))).toList
    let flatList := mkApp2 (mkConst ``List.flatten [.zero]) elemTy (toExpr blocks)
    mkApp2 (mkConst ``Array.mk [.zero]) elemTy flatList

private def quoteFastList {α : Type} [ToExpr α] (xs : List α) : Expr :=
  let a := xs.toArray
  let elemTy := toTypeExpr α
  if a.size ≤ 128 then
    toExpr xs
  else
    let nBlocks := (a.size + 127) / 128
    let blocks : List (List α) := (List.range nBlocks).map fun i =>
      (a.extract (128 * i) (min a.size (128 * (i + 1)))).toList
    mkApp2 (mkConst ``List.flatten [.zero]) elemTy (toExpr blocks)

local instance (priority := 2000) {α : Type} [ToExpr α] : ToExpr (Array α) where
  toTypeExpr := mkApp (mkConst ``Array [.zero]) (toTypeExpr α)
  toExpr := quoteFastArray

deriving instance Lean.ToExpr for FivePointMonotone.Model
deriving instance Lean.ToExpr for FivePointMonotone.Claim
deriving instance Lean.ToExpr for FivePointMonotone.Witness

private def elabStringInput (stx : Syntax) : Elab.Term.TermElabM String := do
  let .lit (.strVal s) ← Elab.Term.elabTerm stx (some (mkConst ``String))
    | throwErrorAt stx "expected a string literal or include_str"
  return s

scoped elab "orderIndexData% " s:term:max : term => do
  let qs ← IO.ofExcept (Wire.readKeys (← elabStringInput s))
  return quoteFastList qs

scoped elab "orderBatchData% " s:term:max : term => do
  let ws ← IO.ofExcept (Wire.readPacket (← elabStringInput s))
  return quoteFastArray ws

end Quoting

end FivePointMonotone.OrderCertificate
