import Force
import Exact
namespace AMIG.Graph
set_option maxHeartbeats 2000000

def delta3 (n k : Nat) := if k%4=0 ∨ (k%2=0 ∧ (n-2)%4=0) then 0 else 1

theorem tileExact (n k : Nat) (hk : 2≤k) (th : threshold 3 3 k ≤ n)
    (good : k%4=0 ∨ (k%2=0 ∧ (n-2)%4=0)) :
    IsMinimum n n 3 3 k (k*(n-2)) := by
  have sc : 16*(16*3)*k ≤ n :=
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_left _ _) th)
  have low (G H : Simple) (f : Mat)
      (gx : free G 3 3 (List.range n) (List.range n))
      (hy : free H 3 3 (List.range n) (List.range n))
      (dom : Dom G H (List.range n) (List.range n) f k) :
      k*(n-2) ≤ mass (List.range n) (List.range n) f := by
    have v := lower G H (List.range n) (List.range n) f k 3 3 (by decide) hk
      (Nat.le_refl _) (by simpa using th) gx hy dom
    simp only [List.length_range,Nat.sub_self,Nat.add_zero] at v
    exact (Nat.le_min.mpr ⟨Nat.mul_le_mul_left k (Nat.sub_le n 2),le_rfl⟩).trans v
  have hl : 5≤n-2 := by omega
  have g := coneFree (circuit (n-2)) (n-2) 2 3 3 (by decide) (by decide)
    (circFree _ hl) (Or.inr (fun i hi => circDegree _ i hl hi))
  have v := tileDom (n-2) (k/2) hl (by omega)
  have w := tileCost (n-2) (k/2)
  rw [Nat.sub_add_cancel (by omega : 2≤n)] at g v w
  rw [show k/2+k/2=k by omega] at v w
  exact ⟨low,_,_,_,g,g,v,Nat.le_antisymm w (low _ _ _ g g v)⟩

theorem fullEqualThree (n k : Nat) (hk : 2≤k) (th : threshold 3 3 k ≤ n)
    (big : cutOff 3 k ≤ n) :
    IsMinimum n n 3 3 k (k*(n-2)+delta3 n k) := by
  unfold delta3
  split
  next good =>
    rw [Nat.add_zero]
    exact tileExact n k hk th good
  next bad =>
    by_cases odd : k%2=1
    · exact equalOddThree n k hk odd big th
    have low (G H : Simple) (f : Mat)
        (gx : free G 3 3 (List.range n) (List.range n))
        (hy : free H 3 3 (List.range n) (List.range n))
        (dom : Dom G H (List.range n) (List.range n) f k) :
        k*(n-2)+1 ≤ mass (List.range n) (List.range n) f := by
      by_contra! h
      have sc : 16*(16*3)*k ≤ n :=
        Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_left _ _) th)
      have e : k*(n-2)+k*2=k*n := by rw [← Nat.mul_add,Nat.sub_add_cancel (by omega : 2≤n)]
      have p := forceFour G H (List.range n) (List.range n) f k 2 3 (by decide) hk
        (Nat.le_refl _) (by simpa using th) List.nodup_range List.nodup_range gx hy dom
        (by rw [List.length_range]; omega) (by rw [List.length_range]; omega) rfl rfl
      rw [List.length_range] at p
      omega
    obtain ⟨G,H,f,x,y,d,w⟩ := bridge n n 3 3 k (by decide) (by decide) hk
      (by decide) (by omega) big
    rw [Nat.sub_self,Nat.add_zero] at w
    exact ⟨low,G,H,f,x,y,d,Nat.le_antisymm w (low G H f x y d)⟩
#print axioms fullEqualThree
end AMIG.Graph
