import EqualThree
import Uniform
namespace AMIG.Graph
set_option maxHeartbeats 2000000

theorem rectThree (n m k : Nat) (hk : 2≤k) (nm : n<m)
    (big : cutOff 3 k ≤ n) (th : threshold 3 3 k ≤ n) :
    IsMinimum n m 3 3 k (min (k*n) (k*(n-2)+(m-n)+1)) := by
  by_cases p : 3≤k
  · exact differentOrders n m 3 3 k (by decide) (by decide) hk (by decide) nm big th (by omega)
  have v : k=2 := by omega
  subst k
  have low (G H : Simple) (f : Mat)
      (gx : free G 3 3 (List.range n) (List.range n))
      (hy : free H 3 3 (List.range m) (List.range m))
      (dom : Dom G H (List.range n) (List.range m) f 2) :
      min (2*n) (2*(n-2)+(m-n)+1) ≤ mass (List.range n) (List.range m) f := by
    by_contra! h
    have sc : 16*(16*3)*2 ≤ n :=
      Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_left _ _) th)
    have u := forceFour G H (List.range n) (List.range m) f 2 2 3 (by decide) hk
      (by simpa using nm.le) (by simpa using th) List.nodup_range List.nodup_range gx hy dom
      (by rw [List.length_range]; omega) (by simp only [List.length_range]; omega) rfl rfl
    simp only [List.length_range] at u
    have b := lower G H (List.range n) (List.range m) f 2 3 3 (by decide) hk
      (by simpa using nm.le) (by simpa using th) gx hy dom
    simp only [List.length_range,Nat.reduceSub] at b
    omega
  refine ⟨low,?_⟩
  by_cases u : 2*n ≤ 2*(n-2)+(m-n)+1
  · rw [Nat.min_eq_left u]
    exact generalUpper n m 3 3 2 (by decide) (by decide) (by omega)
  obtain ⟨G,H,f,x,y,d,w⟩ := bridge n m 3 3 2 (by decide) (by decide) hk
    (by decide) nm.le big
  have l := low G H f x y d
  change mass _ _ _ ≤ 2*(n-2)+(m-n)+1 at w
  exact ⟨G,H,f,x,y,d,by omega⟩

def valueThree (n m k : Nat) :=
  if n=m then k*(n-2)+delta3 n k else min (k*n) (k*(n-2)+(m-n)+1)

def startThree (k N : Nat) :=
  ∀ n, N≤n → ∀ m, n≤m → IsMinimum n m 3 3 k (valueThree n m k)

theorem completeThree (k : Nat) (hk : 2≤k) :
    startThree k (max (cutOff 3 k) (threshold 3 3 k)) := by
  intro n hn m nm
  unfold valueThree
  split
  next e =>
    subst m
    exact fullEqualThree n k hk (le_of_max_le_right hn) (le_of_max_le_left hn)
  next e =>
    exact rectThree n m k hk (by omega) (le_of_max_le_left hn) (le_of_max_le_right hn)

theorem leastThree (k : Nat) (hk : 2≤k) :
    ∃ N, startThree k N ∧ (∀ M, startThree k M → N≤M) ∧
      (startK 3 3 ≤ k → k^2 ≤ 3072*N) ∧ N ≤ constUpper 3 3*k^2 := by
  classical
  have ex : ∃ N, startThree k N := ⟨_,completeThree k hk⟩
  refine ⟨_,Nat.find_spec ex,fun _ t => Nat.find_min' ex t,?_,
    (Nat.find_min' ex (completeThree k hk)).trans (sizeControl 3 3 k (by decide) hk)⟩
  intro high
  have recT : RectStart 3 3 k (Nat.find ex) := by
    intro n hn m nm
    have v := Nat.find_spec ex n hn m nm.le
    rw [valueThree,if_neg (Nat.ne_of_lt nm)] at v
    exact v
  have lo := rectNecessary 3 3 k (Nat.find ex) (by decide) (by decide) high recT
  change (k-1)*(k-1) ≤ 768*Nat.find ex at lo
  have t := Nat.mul_le_mul (show k≤2*(k-1) by omega) (show k≤2*(k-1) by omega)
  nlinarith only [lo,t]

#print axioms weightedEven
#print axioms tileDom
#print axioms rectThree
#print axioms completeThree
#print axioms leastThree
end AMIG.Graph
