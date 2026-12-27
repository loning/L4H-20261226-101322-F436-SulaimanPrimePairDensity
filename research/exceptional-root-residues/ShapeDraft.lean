import Target
import D5.S3.Arith.KrizekTriangularSquareSigmaParity
import Mathlib

namespace SulaimanShape
open ArithmeticFunction

theorem even_mid (k : ℕ) (hk : 5 ≤ k) (hp : (k+3).Prime) : Even k := by
  have h := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  exact Nat.even_iff.mpr (by omega)

theorem odd_gcd_sigma (k : ℕ) (hk : Even k)
    (hp : (sulaimanGcd k).Prime) (hneq : sulaimanGcd k ≠ 2) :
    Odd (sigma 1 k) := by
  by_contra h
  have he := Nat.not_odd_iff_even.mp h
  have hd : 2 ∣ sulaimanGcd k := by
    unfold sulaimanGcd
    rw [← sigma_one_apply]
    exact Nat.dvd_gcd (even_iff_two_dvd.mp hk) (even_iff_two_dvd.mp he)
  exact hneq ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hd).symm

theorem bad_mid_shape {n k : ℕ} (hk : k ∈ sulaimanTerms n)
    (hbad : sulaimanGcd k ≠ 2) :
    IsSquare k ∨ ∃ u : ℕ, k=2*u^2 := by
  simp only [sulaimanTerms, Finset.mem_filter, Finset.mem_Icc] at hk
  apply (D5.S3.Arith.KrizekTriangularSquareSigmaParity.sigma_odd_iff_square_or_twice_square k (by omega)).mp
  exact odd_gcd_sigma k (even_mid k hk.1.1 hk.2.2.1) hk.2.2.2 hbad


theorem bad_mid_refined {n k : ℕ} (hk : k ∈ sulaimanTerms n)
    (hbad : sulaimanGcd k ≠ 2) :
    (∃ v : ℕ, k = 4*v^2) ∨ (∃ v : ℕ, k = 50*v^2) := by
  have hshape := bad_mid_shape hk hbad
  simp only [sulaimanTerms, Finset.mem_filter, Finset.mem_Icc] at hk
  obtain ⟨⟨hmin, _⟩, hminus, hplus, hg⟩ := hk
  have hlarge : 8 < k := by
    by_contra! hsmall
    interval_cases k <;> contradiction
  rcases hshape with ⟨u, hu⟩ | ⟨u, hu⟩
  · have he := Nat.even_iff.mp (even_mid k hmin hplus)
    have hm : (u*u) % 2 = (u%2 * (u%2)) % 2 := Nat.mul_mod _ _ _
    have hzero : u % 2 = 0 := by
      by_contra hz
      have hone : u % 2 = 1 := by omega
      rw [hone] at hm
      rw [hu] at he
      omega
    obtain ⟨v, hv⟩ := Nat.dvd_of_mod_eq_zero hzero
    left
    refine ⟨v, ?_⟩
    rw [hu, hv]
    ring
  · have hm : (u*u) % 5 = (u%5 * (u%5)) % 5 := Nat.mul_mod _ _ _
    have hkm : k % 5 = (2 * ((u*u) % 5)) % 5 := by
      rw [hu, pow_two, Nat.mul_mod]
    have hres : u % 5 = 0 ∨ u % 5 = 1 ∨ u % 5 = 2 ∨ u % 5 = 3 ∨ u % 5 = 4 := by omega
    have hnot2 : k % 5 ≠ 2 := by
      intro h
      have hd : 5 ∣ k+3 := Nat.dvd_of_mod_eq_zero (by omega)
      have he := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hplus).mp hd
      omega
    have hnot3 : k % 5 ≠ 3 := by
      intro h
      have hd : 5 ∣ k-3 := Nat.dvd_of_mod_eq_zero (by omega)
      have he := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hminus).mp hd
      omega
    have hzero : u%5 = 0 := by
      rcases hres with h | h | h | h | h
      · exact h
      all_goals rw [h] at hm; omega
    obtain ⟨v, hv⟩ := Nat.dvd_of_mod_eq_zero hzero
    right
    refine ⟨v, ?_⟩
    rw [hu, hv]
    ring

def badTerms (n : ℕ) : Finset ℕ :=
  (sulaimanTerms n).filter fun k => sulaimanGcd k ≠ 2

theorem bad_card_le (n : ℕ) :
    (badTerms n).card ≤ (n / 4).sqrt + (n / 50).sqrt + 2 := by
  let square := (Finset.range ((n / 4).sqrt + 1)).image fun v => 4*v^2
  let twiceSquare := (Finset.range ((n / 50).sqrt + 1)).image fun v => 50*v^2
  have hsub : badTerms n ⊆ square ∪ twiceSquare := by
    intro k hk
    have ⟨hm, hb⟩ := Finset.mem_filter.mp hk
    have hkn : k ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2
    rcases bad_mid_refined hm hb with ⟨v, hv⟩ | ⟨v, hv⟩
    · apply Finset.mem_union_left
      refine Finset.mem_image.mpr ⟨v, Finset.mem_range.mpr (Nat.lt_succ_of_le ?_), hv.symm⟩
      exact Nat.le_sqrt.mpr (Nat.le_div_iff_mul_le (by decide : 0 < 4) |>.mpr (by rw [hv] at hkn; simpa [pow_two, Nat.mul_comm] using hkn))
    · apply Finset.mem_union_right
      refine Finset.mem_image.mpr ⟨v, Finset.mem_range.mpr (Nat.lt_succ_of_le ?_), hv.symm⟩
      exact Nat.le_sqrt.mpr (Nat.le_div_iff_mul_le (by decide : 0 < 50) |>.mpr (by rw [hv] at hkn; simpa [pow_two, Nat.mul_comm] using hkn))
  have hs : square.card ≤ (n / 4).sqrt + 1 := Finset.card_image_le.trans_eq (Finset.card_range _)
  have ht : twiceSquare.card ≤ (n / 50).sqrt + 1 := Finset.card_image_le.trans_eq (Finset.card_range _)
  have h := (Finset.card_le_card hsub).trans (Finset.card_union_le square twiceSquare)
  omega

#print axioms SulaimanShape.bad_mid_shape
#print axioms SulaimanShape.bad_mid_refined
#print axioms SulaimanShape.bad_card_le

end SulaimanShape
