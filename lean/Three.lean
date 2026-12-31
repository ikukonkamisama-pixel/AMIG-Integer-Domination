import AllOrders
namespace AMIG.Graph

def OddThreeStart (k N : Nat) :=
  RectStart 3 3 k N ∧ ∀ n, N≤n → IsMinimum n n 3 3 k (k*(n-2)+1)

theorem leastOddThree (k : Nat) (odd : k%2=1) (hk : max (startK 3 3) 5 ≤ k) :
    ∃ N, OddThreeStart k N ∧ (∀ M, OddThreeStart k M → N≤M) ∧
      k^2 ≤ 3072*N ∧ N ≤ constUpper 3 3*k^2 := by
  classical
  have pos : 2≤k := by
    have h := Nat.le_trans (Nat.le_max_right _ _) hk
    exact Nat.le_trans (by decide : 2≤5) h
  obtain ⟨T,t,minT,lo,hi⟩ := leastRect 3 3 k (by decide) (by decide) (by decide) hk
  have up : OddThreeStart k (constUpper 3 3*k^2) := by
    refine ⟨fun n hn => t n (hi.trans hn),?_⟩
    intro n hn
    have q := (sizeControl 3 3 k (by decide) pos).trans hn
    exact equalOddThree n k pos odd (le_of_max_le_left q) (le_of_max_le_right q)
  have ex : ∃ N, OddThreeStart k N := ⟨_,up⟩
  exact ⟨_,Nat.find_spec ex,fun _ v => Nat.find_min' ex v,
    lo.trans (Nat.mul_le_mul_left _ (minT _ (Nat.find_spec ex).1)),Nat.find_min' ex up⟩

#print axioms coneFree
#print axioms boardDom
#print axioms boardCost
#print axioms leastOddThree
end AMIG.Graph
