import Exact
namespace AMIG.Graph
set_option maxHeartbeats 2500000

def RectStart (r s k N : Nat) :=
  ∀ n, N≤n → ∀ m, n<m →
    IsMinimum n m r s k (min (k*n) (k*(n-(r-1))+(m-n)+1))

def constUpper (r s : Nat) :=
  (r-1) + roomSize (r-2) 1 + 32*(r-1)^3*(1+(r-1))^2 + (r-1) + linearFactor r s

theorem sizeControl (r s k : Nat) (hr : 3≤r) (hk : 2≤k) :
    max (cutOff r k) (threshold r s k) ≤ constUpper r s*k^2 := by
  have one : 1≤k^2 := by nlinarith
  have kk : k≤k^2 := by nlinarith
  have x := Nat.le_mul_of_pos_right (r-1) one
  have y := Nat.le_mul_of_pos_right (roomSize (r-2) 1) one
  have z := Nat.mul_le_mul_left (r-1) kk
  have u := (thresholdLinear r s k hr (by omega)).trans (Nat.mul_le_mul_left (linearFactor r s) kk)
  have b : k-1+(r-1) ≤ (1+(r-1))*k := by
    rw [Nat.add_mul,Nat.one_mul]
    have w := Nat.le_mul_of_pos_right (r-1) (by omega : 0<k)
    omega
  have v := Nat.mul_le_mul_left (32*(r-1)^3) (Nat.pow_le_pow_left b 2)
  rw [Nat.mul_pow,← Nat.mul_assoc] at v
  unfold constUpper cutOff
  rw [Nat.add_mul,Nat.add_mul,Nat.add_mul,Nat.add_mul]
  change roomSize (r-1) (k-1) ≤ _ at v
  omega

theorem rectNecessary (r s k N : Nat) (hr : 3≤r) (hs : r≤s)
    (hk : startK r s ≤ k) (h : RectStart r s k N) :
    (k-1)*(k-1) ≤ 128*r*(s-1)*N := by
  apply onsetLower r s k N hr hs hk
  intro n hn
  obtain ⟨G,H,f,x,y,d,w⟩ := (h n hn (n+2) (by omega)).2
  exact ⟨G,H,f,x,y,d,by omega⟩

theorem leastRect (r s k : Nat) (hr : 3≤r) (hs : r≤s)
    (cap : (r-2)*(1+(r-2)) < s) (hk : max (startK r s) (s+2) ≤ k) :
    ∃ N, RectStart r s k N ∧ (∀ M, RectStart r s k M → N≤M) ∧
      k^2 ≤ 512*r*(s-1)*N ∧ N ≤ constUpper r s*k^2 := by
  classical
  have pos : 2≤k := by omega
  have st : s-1 < (r-1)*(k-1) := by
    have t := Nat.le_mul_of_pos_left (k-1) (by omega : 0<r-1)
    omega
  have up : RectStart r s k (constUpper r s*k^2) := by
    intro n hn m nm
    have a := (sizeControl r s k hr pos).trans hn
    exact differentOrders n m r s k hr hs pos cap nm (le_of_max_le_left a)
      (le_of_max_le_right a) st
  have ex : ∃ N, RectStart r s k N := ⟨_,up⟩
  have lo := rectNecessary r s k (Nat.find ex) hr hs (by omega) (Nat.find_spec ex)
  refine ⟨_,Nat.find_spec ex,fun _ t => Nat.find_min' ex t,?_,Nat.find_min' ex up⟩
  have t := Nat.mul_le_mul (show k≤2*(k-1) by omega) (show k≤2*(k-1) by omega)
  nlinarith only [lo,t]

#print axioms leastRect
end AMIG.Graph
