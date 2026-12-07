import FivePointMonotone.Solutions.Orders.B02.Gram

namespace FivePointMonotone.Solutions.Orders.Batches.Two
open OrderCertificate Gram Sparse Sparse.Tree

/- The last ten equations are used literally, even when an index
appears twice. The other equalities and the inequalities are normalized. -/
def stress (ms : Array Mask) (idx : Mask → ℕ) (f : Row → Row) : Array Row := Id.run do
  let ds := ms.filter (· != full)
  let z := fun d e => ms.size * 10 + (idx d * 10 + e)
  let mut eqs := #[]
  for (i,j,k) in triples do
    for s in exteriors i j k do
      let mut terms : Row := #[]
      for (t,e,sgn) in variants i j k do
        for d in ds do
          if !hasEdge d (edge t s) then
            terms := terms.push (z d e,sgn)
      eqs := eqs.push (f terms)
  return eqs

def tailRows (ms : Array Mask) (idx : Mask → ℕ) : Array Row := Id.run do
  let ds := ms.filter (· != full)
  let x := fun c e => idx c * 10 + e
  let z := fun d e => ms.size * 10 + x d e
  let mut eqs := #[]
  for e in [0:10] do
    eqs := eqs.push ((#[(x 0 e,-1)] : Row) ++ ds.map (fun c => (z c e,1)))
  return eqs

def inequalities (m : Model) : Array Row :=
  (distanceRows m.allowed m.contactNumerator m.contactDenominator).map fun row =>
    row.map fun (c,e,k) => (locate m.allowed c * 10 + e,k)

def front (ms : Array Mask) : Array Row :=
  Gram.rows ms (locate ms) id ++ stress ms (locate ms) id

def lastRows (ms : Array Mask) : Array Row := tailRows ms (locate ms)

def evaluate (w : Witness) : Option Tree :=
  let ms := w.model.allowed
  replay 9 (axes ms).size (front ms ++ lastRows ms) (inequalities w.model) w.multipliers

/-- A single positive coordinate over the empty cut certifies *every*
claim, independently of the ranks and of the requested orientation. -/
def test (w : Witness) (i : ℕ) : Bool :=
  let ms := w.model.allowed
  match evaluate w with
  | none => false
  | some t =>
    (List.range (axes ms).size).all (fun k => 0 ≤ get 9 t k) &&
      i < (axes ms).size && 0 < get 9 t i && (axes ms)[i]!.c == 0 && (axes ms)[i]!.d.isNone

set_option maxHeartbeats 4000000 in
theorem expand (m : Model) (h : m.gramOnly = false) (start : Array Row) :
    afterGram m start = start ++ (stress m.allowed (locate m.allowed) id).map normalized ++
      lastRows m.allowed := by
  rw [lastRows,← index]
  have t : triples = [(0,1,2),(0,1,3),(0,1,4),(0,2,3),(0,2,4),
    (0,3,4),(1,2,3),(1,2,4),(1,3,4),(2,3,4)] := by decide
  have e0 : exteriors 0 1 2 = [3,4] := by decide
  have e1 : exteriors 0 1 3 = [2,4] := by decide
  have e2 : exteriors 0 1 4 = [2,3] := by decide
  have e3 : exteriors 0 2 3 = [1,4] := by decide
  have e4 : exteriors 0 2 4 = [1,3] := by decide
  have e5 : exteriors 0 3 4 = [1,2] := by decide
  have e6 : exteriors 1 2 3 = [0,4] := by decide
  have e7 : exteriors 1 2 4 = [0,3] := by decide
  have e8 : exteriors 1 3 4 = [0,2] := by decide
  have e9 : exteriors 2 3 4 = [0,1] := by decide
  have r : List.range' 0 10 1 = [0,1,2,3,4,5,6,7,8,9] := by decide
  simp only [afterGram,h,Bool.not_false,↓reduceIte,stress,tailRows,t,
    e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,Std.Legacy.Range.forIn_eq_forIn_range',
    show ([0:10] : Std.Legacy.Range).size = 10 by decide,r,
    List.forIn_cons,List.forIn_nil,Bind.bind,Pure.pure,Id.run,id,Array.map_push,
    Array.map_empty,Array.append_push,Array.append_empty]

theorem allRows (m : Model) (h : m.gramOnly = false) :
    (twoSystem m).eqs = (front m.allowed).map normalized ++ lastRows m.allowed := by
  rw [equations,expand m h,front,Array.map_append]

theorem distances (m : Model) (g : m.geometry = true) :
    (twoSystem m).ineqs = (inequalities m).map normalized := by
  rw [inequalities,Array.map_map,← index]
  cases h : m.gramOnly <;> simp only [twoSystem,h,g,Bool.not_false,Bool.not_true,
    Bool.false_eq_true,↓reduceIte] <;> rfl

theorem evaluated {w : Witness} {t : Tree}
    (ht : w.model.three = false) (hg : w.model.geometry = true)
    (hs : w.model.gramOnly = false) (bound : (axes w.model.allowed).size ≤ 2^9)
    (ok : evaluate w = some t) :
    replayResidual (buildSystem w.model).axes.size (buildSystem w.model).eqs
      (buildSystem w.model).ineqs w.multipliers =
        some (vector 9 (axes w.model.allowed).size t) := by
  have ha : (twoSystem w.model).axes = axes w.model.allowed := by
    simp only [twoSystem,hs,Bool.not_false,↓reduceIte]
    rfl
  rw [buildSystem,ite_eq_right (by simp [ht]),ha,allRows _ hs,distances _ hg]
  apply transport ((Related.normalize _ _).append (Related.identity _ _)) (Related.normalize _ _)
  rw [Tree.replay_eq bound]
  exact congrArg (Option.map (vector 9 (axes w.model.allowed).size)) ok

theorem positive {w : Witness} {i : ℕ}
    (ht : w.model.three = false) (hg : w.model.geometry = true)
    (hs : w.model.gramOnly = false) (bound : (axes w.model.allowed).size ≤ 2^9)
    (ok : test w i = true) : PositiveResidual w := by
  unfold test at ok
  dsimp only at ok
  generalize he : evaluate w = out at ok
  cases out with
  | none => contradiction
  | some t =>
    simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Option.isNone_iff_eq_none] at ok
    obtain ⟨⟨⟨⟨hn,lt⟩,pos⟩,hc⟩,hd⟩ := ok
    refine ⟨_,evaluated ht hg hs bound he,?_,?_⟩
    · intro z hz
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp
        (show z ∈ (List.range (axes w.model.allowed).size).map (get 9 t) by simpa [vector] using hz)
      exact of_decide_eq_true (List.all_eq_true.mp hn j hj)
    · intro p _
      have ha : (buildSystem w.model).axes = axes w.model.allowed := by
        simp only [buildSystem,ht,twoSystem,hs,Bool.false_eq_true,Bool.not_false,↓reduceIte]
        rfl
      refine ⟨i,by rw [ha]; exact lt,by rwa [at_vector lt],?_⟩
      have zero : 0 ∈ chain (oriented p) := by
        rw [Rank.chain_eq]
        exact List.mem_toArray.mpr (List.mem_map.mpr
          ⟨0,List.mem_range.mpr (by omega),rfl⟩)
      rw [ha]
      simp [axisActive,hc,hd,zero]

end FivePointMonotone.Solutions.Orders.Batches.Two
