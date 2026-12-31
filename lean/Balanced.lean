import Circuit
namespace AMIG.Graph
set_option maxHeartbeats 2000000

def strip (L t : Nat) : Mat := fun i j =>
  if i<L then (if j=L then shade t i else 0) +
    (if j=L+1 then t-shade t i else 0) else 0

def tiled (L t : Nat) : Mat := fun i j => strip L t i j + strip L t j i

theorem stripCost (L t : Nat) :
    mass (List.range (L+2)) (List.range (L+2)) (strip L t) ≤ L*t := by
  let X := List.range (L+2)
  have a : mass X X (strip L t) ≤ sum X (fun i => if i<L then t else 0) := by
    apply le
    intro i _
    unfold strip
    by_cases p : i<L
    · simp only [if_pos p,add]
      have u := diagonalSum X List.nodup_range L (shade t i)
      have v := diagonalSum X List.nodup_range (L+1) (t-shade t i)
      have w : shade t i ≤ t := by unfold shade; split <;> omega
      omega
    · simp [p,con]
  have e : sum X (fun i => if i<L then t else 0) =
      sum X (fun i => t * (if decide (i<L) then 1 else 0)) := by
    apply eq; intro i _; by_cases u : i<L <;> simp [u]
  rw [e,mul,unitSum] at a
  have b : (X.filter (fun i => decide (i<L))).length ≤ L := by
    have q : (X.filter (fun i => decide (i<L))).length ≤ (List.range L).length := by
      apply subsetLen (List.nodup_range.sublist List.filter_sublist)
      intro i hi
      exact List.mem_range.mpr (of_decide_eq_true (List.mem_filter.mp hi).2)
    simpa using q
  rw [Nat.mul_comm]
  exact Nat.le_trans a (Nat.mul_le_mul_left _ b)

theorem tileCost (L t : Nat) :
    mass (List.range (L+2)) (List.range (L+2)) (tiled L t) ≤ (t+t)*L := by
  have u := stripCost L t
  have v := u
  rw [turn] at v
  rw [Nat.add_mul,Nat.mul_comm t L]
  unfold mass tiled
  simp only [add]
  exact Nat.add_le_add u v

theorem tilePair (L t i : Nat) (hi : i<L) :
    tiled L t i L + tiled L t i (L+1) = t := by
  simp [tiled,strip,hi,show ¬L+1<L by omega]
  unfold shade; split <;> omega

theorem tileSym (L t i j : Nat) : tiled L t i j = tiled L t j i := Nat.add_comm _ _

theorem tileSide (L t i j : Nat) (hl : 5≤L) (hi : i<L+2) (hj : j<L+2)
    (ok : t%2=0 ∨ L%4=0) :
    t ≤ horiz (cone (circuit L) L) (List.range (L+2)) (tiled L t) i j +
      (if i<L then tiled L t i j else 0) := by
  let Y := (List.range (L+2)).filter ((cone (circuit L) L).edge j)
  change t ≤ sum Y _ + _
  by_cases p : i<L
  · rw [if_pos p]
    have h := tilePair L t i p
    have a (w : j≠L) : L ∈ Y := by simp [Y,cone,w]
    have b (w : j≠L+1) : L+1 ∈ Y := by simp [Y,cone,w]
    by_cases x : j=L
    · have u := oneSum Y (tiled L t i) (L+1) (b (by omega))
      rw [x]; omega
    by_cases y : j=L+1
    · have u := oneSum Y (tiled L t i) L (a x)
      rw [y]; omega
    have u := twoSum Y (tiled L t i) L (L+1) (a x) (b y) (by omega)
    omega
  · let z := if j<L then j else 0
    obtain ⟨u,v,ul,vl,ne,eu,ev,sh⟩ := circPair L t z hl (by unfold z; split <;> omega) ok
    have mem (x : Nat) (xl : x<L) (e : (circuit L).edge z x = true) : x ∈ Y := by
      apply List.mem_filter.mpr
      refine ⟨List.mem_range.mpr (by omega),?_⟩
      by_cases r : j<L
      · simpa [cone,r,xl,z] using e
      · simp [cone,r,show j≠x by omega]
    have b := twoSum Y (tiled L t i) u v (mem u ul eu) (mem v vl ev) ne
    have s : tiled L t i u + tiled L t i v = t := by
      have y : i=L ∨ i=L+1 := by omega
      rcases y with y|y <;> rw [y] <;> simp (config := {failIfUnchanged := false}) [tiled,strip,ul,vl,show ¬L+1<L by omega] <;> omega
    omega

theorem tileDom (L t : Nat) (hl : 5≤L) (ok : t%2=0 ∨ L%4=0) :
    Dom (cone (circuit L) L) (cone (circuit L) L)
      (List.range (L+2)) (List.range (L+2)) (tiled L t) (t+t) := by
  intro i xi j xj
  have hi := List.mem_range.mp xi
  have hj := List.mem_range.mp xj
  have u := tileSide L t i j hl hi hj ok
  have v := tileSide L t j i hl hj hi ok
  have e : flip (tiled L t) = tiled L t := by funext x y; exact tileSym _ _ _ _
  rw [e]
  rw [tileSym L t j i] at v
  constructor
  · have cap (x y : Nat) : strip L t x y ≤ t := by
      unfold strip shade; repeat' first | split | omega
    exact Nat.add_le_add (cap i j) (cap j i)
  · by_cases p : i<L
    · by_cases q : j<L
      · have w : tiled L t i j = 0 := by
          unfold tiled strip; repeat' first | split | omega
        rw [w] at u v ⊢; simp only [ite_self,Nat.add_zero] at u v; omega
      · rw [if_neg q] at v; rw [if_pos p] at u; omega
    · rw [if_neg p] at u
      split at v <;> omega
end AMIG.Graph
