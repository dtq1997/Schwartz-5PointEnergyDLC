import FivePointMonotone.Solutions.Orders.B02.Plain

namespace FivePointMonotone.Solutions.Orders.Batches.Grid

open Triple

/-! A certified small table for masks. Both field widths are hints. We
check the answer at every stored pair, and separately prove that the
candidate never returns a value outside the domain. Failure of validation
(for example, two equal pairs) selects the general lookup algorithm. -/

def locations (ms : Array Mask) : ℕ :=
  ms.toList.zipIdx.foldl (fun z (c,i) => if c < 1024 then z ||| (i <<< (5*c)) else z) 0

def rank (z c : ℕ) := if c < 1024 then (z >>> (5*c)) % 32 else 0

def offset (z : ℕ) (p : Mask × Mask) := 10 * (32 * rank z p.1 + rank z p.2)

def codes (z : ℕ) (ps : Fast.Pairs) : ℕ :=
  ps.toList.zipIdx.foldl (fun v (p,i) => v ||| (i <<< offset z p)) 0

def guess (ms : Array Mask) (z v : ℕ) (p : Mask × Mask) : Option ℕ :=
  if ms[rank z p.1]? == some p.1 && ms[rank z p.2]? == some p.2 &&
      p.2 != full && (subset p.1 p.2 || subset p.2 p.1) then
    some ((v >>> offset z p) % 1024)
  else none

lemma sound {ms : Array Mask} {z v : ℕ} {p : Mask × Mask}
    (h : guess ms z v p ≠ none) : p ∈ nested ms := by
  obtain ⟨c,d⟩ := p
  unfold guess at h
  split at h
  · rename_i hit
    simp only [Bool.and_eq_true,beq_iff_eq] at hit
    obtain ⟨⟨⟨hc,hd⟩,nf⟩,cmp⟩ := hit
    exact mem_nested.mpr ⟨Array.mem_iff_getElem?.mpr ⟨_,hc⟩,
      Array.mem_filter.mpr ⟨Array.mem_iff_getElem?.mpr ⟨_,hd⟩,nf⟩,cmp⟩
  · contradiction

def validate (ps : Fast.Pairs) (f : Mask × Mask → Option ℕ) :=
  ps.toList.zipIdx.all fun (p,i) => f p == some i

lemma checked {ps : Fast.Pairs} {f : Mask × Mask → Option ℕ}
    (domain : ∀ p, f p ≠ none → p ∈ ps) (h : validate ps f = true) :
    f = (table ps).get? := by
  funext p
  rw [Std.HashMap.get?_eq_getElem?]
  have found := lookup ps p
  cases e : (table ps)[p]? with
  | none =>
    simp only [e] at found
    exact Classical.byContradiction (fun hn => found (domain p hn))
  | some i =>
    simp only [e] at found
    have he : ps.toList[i]? = some p := by
      simpa using (show ps[i]? = some p from
        Array.getElem?_eq_some_iff.mpr ⟨found.1,by simpa [getElem!_pos ps i found.1] using found.2⟩)
    exact beq_iff_eq.mp (List.all_eq_true.mp h (p,i) (List.mk_mem_zipIdx_iff_getElem?.mpr he))

def find (ms : Array Mask) : Mask × Mask → Option ℕ :=
  let ps := nested ms
  let z := locations ms
  let f := guess ms z (codes z ps)
  if validate ps f then f else Fast.Directory.find ps

theorem correct (ms : Array Mask) : find ms = (table (nested ms)).get? := by
  unfold find
  dsimp only
  split
  · rename_i ok
    exact checked (fun _ => sound) ok
  · rw [Fast.Directory.correct,← Fast.fast_index]

end FivePointMonotone.Solutions.Orders.Batches.Grid
