import Bridge
namespace AMIG.Graph
set_option maxHeartbeats 2000000

theorem differentOrders (n m r s k : Nat) (hr : 3≤r) (hs : r≤s) (hk : 2≤k)
    (cap : (r-2)*(1+(r-2)) < s) (nm : n<m) (big : cutOff r k ≤ n)
    (th : threshold r s k ≤ n) (strict : s-1 < (r-1)*(k-1)) :
    IsMinimum n m r s k (min (k*n) (k*(n-(r-1))+(m-n)+1)) := by
  constructor
  · intro G H f gx hy dom
    simpa only [List.length_range] using unequalDefect G H (List.range n) (List.range m)
      f k r s (by omega) hk (by simpa using nm) (by simpa using th)
      List.nodup_range List.nodup_range gx hy dom strict
  · by_cases u : k*n ≤ k*(n-(r-1))+(m-n)+1
    · rw [Nat.min_eq_left u]
      exact generalUpper n m r s k (by omega) hs (by omega)
    obtain ⟨G,H,f,gx,hy,dom,w⟩ := bridge n m r s k hr hs hk cap nm.le big
    have t := unequalDefect G H (List.range n) (List.range m)
      f k r s (by omega) hk (by simpa using nm) (by simpa using th)
      List.nodup_range List.nodup_range gx hy dom strict
    simp only [List.length_range] at t
    exact ⟨G,H,f,gx,hy,dom,by omega⟩

theorem equalOddThree (n k : Nat) (hk : 2≤k) (odd : k%2=1)
    (big : cutOff 3 k ≤ n) (th : threshold 3 3 k ≤ n) :
    IsMinimum n n 3 3 k (k*(n-2)+1) := by
  have low (G H : Simple) (f : Mat)
      (gx : free G 3 3 (List.range n) (List.range n))
      (hy : free H 3 3 (List.range n) (List.range n))
      (dom : Dom G H (List.range n) (List.range n) f k) :
      k*(n-2)+1 ≤ mass (List.range n) (List.range n) f := by
    simpa only [List.length_range] using oddDefect G H (List.range n) (List.range n)
      f k 3 (by decide) hk rfl (by simpa using th) List.nodup_range List.nodup_range gx hy dom odd
  obtain ⟨G,H,f,gx,hy,dom,w⟩ := bridge n n 3 3 k (by decide) (by decide) hk
    (by decide) (by omega) big
  rw [Nat.sub_self,Nat.add_zero] at w
  exact ⟨low,G,H,f,gx,hy,dom,Nat.le_antisymm w (low G H f gx hy dom)⟩

#print axioms differentOrders
#print axioms equalOddThree
end AMIG.Graph
