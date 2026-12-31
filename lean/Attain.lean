import OddLabels
import SharpLower
namespace AMIG.Graph
set_option maxHeartbeats 1800000

theorem balancedAttain (n d t : Nat) (hd : 1≤d) (ht : 1≤t)
    (th : threshold (d+1) (d+1) (2*t) ≤ n)
    (space : Paired.space d ≤ n-d) (dv : 2*d ∣ n-d) :
    IsMinimum n n (d+1) (d+1) (2*t) (2*t*(n-d)) := by
  have sc : 16*(16*(d+1))*(2*t) ≤ n :=
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_left _ _) th)
  have v := Nat.mul_le_mul_left (16*(16*(d+1))) (show 1≤2*t by omega)
  have e : n-d+d=n := Nat.sub_add_cancel (by omega)
  have low (G H : Simple) (f : Mat) (gx : free G (d+1) (d+1) (List.range n) (List.range n))
      (hy : free H (d+1) (d+1) (List.range n) (List.range n))
      (dom : Dom G H (List.range n) (List.range n) f (2*t)) :
      2*t*(n-d) ≤ mass (List.range n) (List.range n) f := by
    have u := balancedLower G H (List.range n) (List.range n) f (2*t) d hd
      (by omega) rfl (by simpa using th) List.nodup_range List.nodup_range gx hy dom
    rw [List.length_range] at u
    omega
  obtain ⟨G,ban,degB,sup⟩ := Paired.make d (n-d) t hd dv space
  have freeG := coneFree G (n-d) d (d+1) (d+1) (by omega) le_rfl ban
    (Or.inr (fun i hi => Nat.lt_succ_of_le (degB i hi)))
  have dom := Paired.boardDom G G (n-d) (n-d) d d t t hd hd sup sup
  have cost := Paired.boardCost (n-d) (n-d) d d t t
  rw [e] at freeG dom cost
  rw [← two_mul] at dom
  rw [← two_mul,← Nat.mul_assoc,Nat.mul_comm 2 (n-d),Nat.mul_assoc,Nat.mul_comm (n-d)] at cost
  exact ⟨low,_,_,_,freeG,freeG,dom,Nat.le_antisymm cost (low _ _ _ freeG freeG dom)⟩
#print axioms balancedAttain
end AMIG.Graph
