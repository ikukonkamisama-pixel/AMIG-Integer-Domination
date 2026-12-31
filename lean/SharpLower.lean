import Period
namespace AMIG.Graph
set_option maxHeartbeats 2000000

def correction (d n k : Nat) := if k%2=0 ∧ period d (k/2) ∣ n-d then 0 else 1

theorem balancedLower (G H : Simple) (x y : V) (f : Mat) (k d : Nat)
    (hd : 1 ≤ d) (hk : 2 ≤ k) (nm : x.length = y.length)
    (big : threshold (d+1) (d+1) k ≤ x.length) (nd : x.Nodup) (md : y.Nodup)
    (gx : free G (d+1) (d+1) x x) (hy : free H (d+1) (d+1) y y)
    (dom : Dom G H x y f k) :
    k*(x.length-d)+correction d x.length k ≤ mass x y f := by
  have lo := lower G H x y f k (d+1) (d+1) (by omega) hk (Nat.le_of_eq nm) big gx hy dom
  rw [← nm,Nat.sub_self,Nat.add_zero,Nat.succ_sub_one,
    Nat.min_eq_right (Nat.mul_le_mul_left k (Nat.sub_le _ _))] at lo
  unfold correction
  split
  · exact lo
  next bad =>
    apply Classical.byContradiction
    intro fail
    have sc : 16*(16*(d+1))*k ≤ x.length :=
      Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_left _ _) big)
    have b := Nat.mul_le_mul_left (16*(16*(d+1))) hk
    have e : k*(x.length-d)+k*d=k*x.length := by
      rw [← Nat.mul_add,Nat.sub_add_cancel (by omega : d≤x.length)]
    have p := Nat.mul_pos (by omega : 0<k) hd
    obtain ⟨ev,u,_⟩ := forceArithmetic G H x y f k d (d+1) hd hk (Nat.le_of_eq nm)
      big nd md gx hy dom (by omega) (by omega) rfl
    exact bad ⟨ev,(periodIff _ _ _ hd).mp u⟩

theorem balancedRectLower (G H : Simple) (x y : V) (f : Mat) (k d : Nat)
    (hd : 1 ≤ d) (hk : 2 ≤ k) (nm : x.length < y.length)
    (big : threshold (d+1) (d+1) k ≤ x.length) (nd : x.Nodup) (md : y.Nodup)
    (gx : free G (d+1) (d+1) x x) (hy : free H (d+1) (d+1) y y)
    (dom : Dom G H x y f k) :
    min (k*x.length) (k*(x.length-d)+(y.length-x.length)+1) ≤ mass x y f := by
  by_cases p : 3≤k
  · have strict : d < d*(k-1) := by
      have v := Nat.mul_le_mul_left d (show 2≤k-1 by omega)
      omega
    exact unequalDefect G H x y f k (d+1) (d+1) (by omega) hk nm big nd md gx hy dom strict
  have v : k=2 := by omega
  subst k
  apply Classical.byContradiction
  intro fail
  have lo := lower G H x y f 2 (d+1) (d+1) (by omega) hk (Nat.le_of_lt nm) big gx hy dom
  rw [Nat.succ_sub_one] at lo
  obtain ⟨_,u,w⟩ := forceArithmetic G H x y f 2 d (d+1) hd hk (Nat.le_of_lt nm)
    big nd md gx hy dom (by omega) (by omega) rfl
  have rule (n : Nat) (a : Arithmetic d (2/2) n) : 2*d ∣ n := by
    simpa using a.2.2
  have gap := Nat.dvd_sub (rule _ w) (rule _ u)
  have sc : 16*(16*(d+1))*2 ≤ x.length :=
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_left _ _) big)
  have z := Nat.le_of_dvd (by omega : 0<y.length-d-(x.length-d)) gap
  omega

theorem balancedSaturation (n m k d : Nat) (hd : 1≤d) (hk : 2≤k) (nm : n<m)
    (th : threshold (d+1) (d+1) k ≤ n) (gap : n+k*d ≤ m+1) :
    IsMinimum n m (d+1) (d+1) k (k*n) := by
  constructor
  · intro G H f gx hy dom
    have v := balancedRectLower G H (List.range n) (List.range m) f k d hd hk
      (by simpa using nm) (by simpa using th) List.nodup_range List.nodup_range gx hy dom
    simp only [List.length_range] at v
    have u := Nat.mul_le_mul_left k (show n≤n-d+d by omega)
    rw [Nat.mul_add] at u
    omega
  · exact generalUpper _ _ _ _ _ (by omega) (by omega) (by omega)

#print axioms balancedLower
#print axioms balancedRectLower
#print axioms balancedSaturation
end AMIG.Graph
