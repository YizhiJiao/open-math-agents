import OMAStatements.S_mo_506281

/-!
# A sufficient arithmetic test for a primitive weird number with an odd prime cube

Start with a deficient core 2m that already contains the cube and adjoin one
new prime q. If S is the divisor sum of the core and D is its deficiency,
the excess of 2mq is S - Dq. The construction works when this excess is
greater than three and smaller than every prime factor of mq.
-/

namespace OMA.R_mo_506281_R2

open Finset

/-- Exclude abundant proper divisors using a bound on their quotients. -/
def H1 : Prop :=
  ∀ m h : ℕ, h < m → Odd m →
    (∀ r : ℕ, r.Prime → r ∣ m → h < r) →
    (∑ d ∈ (2 * m).divisors, d) = 2 * (2 * m) + h →
    ∀ d ∈ (2 * m).properDivisors, ¬ d.Abundant

/-- Find a deficient core and a new prime in the interval where its excess
is too large for divisors of two and too small for the other prime factors. -/
def H2 : Prop :=
  ∃ p m q D h : ℕ, p.Prime ∧ Odd p ∧ p ^ 3 ∣ m ∧ Odd m ∧
    q.Prime ∧ ¬ q ∣ 2 * m ∧ 0 < D ∧ 3 < h ∧ h < m ∧ h < q ∧
    (∀ r : ℕ, r.Prime → r ∣ m → h < r) ∧
    D + (∑ d ∈ (2 * m).divisors, d) = 4 * m ∧
    D * q + h = ∑ d ∈ (2 * m).divisors, d

/-- Every prime in a divisor of size at most the excess is too small to divide the cofactor. -/
theorem small_divisor_of_product {b m h d : ℕ}
    (hlarge : ∀ p : ℕ, p.Prime → p ∣ m → h < p)
    (hd : d ∣ b*m) (hdpos : 0 < d) (hle : d ≤ h) : d ∣ b := by
  have co : d.Coprime m := by
    by_contra fail
    obtain ⟨p, hp, hpd, hpm⟩ := Nat.Prime.not_coprime_iff_dvd.mp fail
    exact (not_lt_of_ge ((Nat.le_of_dvd hdpos hpd).trans hle)) (hlarge p hp hpm)
  exact co.dvd_of_dvd_mul_right hd

/-- A pseudoperfect representation leaves a complementary set totaling the excess.
Under the prime gap, the divisors eligible for that complement sum to too little. -/
theorem weird_of_prime_gap {b m h : ℕ} (hb : b ≠ 0)
    (hgap : (∑ d ∈ b.divisors, d) < h)
    (hlarge : ∀ p : ℕ, p.Prime → p ∣ m → h < p)
    (hs : ∑ d ∈ (b*m).properDivisors, d = b*m + h) : (b*m).Weird := by
  refine ⟨show b*m < ∑ d ∈ (b*m).properDivisors, d by omega, ?_⟩
  rintro ⟨_, s, hsub, hsum⟩
  let t := (b*m).properDivisors \ s
  have ht : ∑ d ∈ t, d = h := by
    have split := Finset.sum_sdiff (f := fun k : ℕ => k) hsub
    change (∑ d ∈ t, d) + (∑ d ∈ s, d) = ∑ d ∈ (b*m).properDivisors, d at split
    omega
  have hsmall : t ⊆ b.divisors := by
    intro d hd
    have hmem := (Finset.mem_sdiff.mp hd).1
    have hle : d ≤ ∑ k ∈ t, k :=
      Finset.single_le_sum (f := fun k : ℕ => k) (fun _ _ => Nat.zero_le _) hd
    exact Nat.mem_divisors.mpr ⟨small_divisor_of_product hlarge
      (Nat.mem_properDivisors.mp hmem).1 (Nat.pos_of_mem_properDivisors hmem)
      (hle.trans ht.le), hb⟩
  have bound := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k : ℕ => k)
    hsmall (fun _ _ _ => Nat.zero_le _)
  omega

/-- If an abundant number divides another number, the quotient is at most the
divisor-sum excess of the multiple. -/
theorem quotient_le_excess {d k : ℕ} (hk : 0 < k) (ha : d.Abundant) :
    2 * (d * k) + k ≤ ∑ x ∈ (d * k).divisors, x := by
  have hd : 0 < d := by
    by_contra! h
    exact Nat.not_abundant_zero ((by omega : d = 0) ▸ ha)
  have hs : d.divisors.image (fun x => x * k) ⊆ (d * k).divisors := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    exact Nat.mem_divisors.mpr ⟨mul_dvd_mul_right (Nat.mem_divisors.mp hx).1 k,
      (Nat.mul_pos hd hk).ne'⟩
  calc
    2 * (d * k) + k = (2 * d + 1) * k := by ring
    _ ≤ (∑ x ∈ d.divisors, x) * k :=
      Nat.mul_le_mul_right k (Nat.abundant_iff_sum_divisors.mp ha)
    _ = ∑ y ∈ d.divisors.image (fun x => x * k), y := by
      rw [sum_mul, sum_image]
      exact (mul_left_injective₀ hk.ne').injOn
    _ ≤ ∑ y ∈ (d * k).divisors, y := sum_le_sum_of_subset hs

/-- The large odd prime factors exclude every small quotient other than two.
The odd half has divisor sum strictly below twice its value. -/
theorem proper_not_abundant_of_gap {m h : ℕ} (hm : h < m) (hodd : Odd m)
    (hlarge : ∀ p : ℕ, p.Prime → p ∣ m → h < p)
    (hs : (∑ x ∈ (2 * m).divisors, x) = 2 * (2 * m) + h) :
    ∀ d ∈ (2 * m).properDivisors, ¬d.Abundant := by
  intro d hd ha
  obtain ⟨k, hk, heq⟩ := (Nat.mem_properDivisors_iff_exists (by omega)).mp hd
  have bound := quotient_le_excess (k := k) (by omega) ha
  rw [← heq, hs] at bound
  have hkm : k ∣ 2 * m := ⟨d, heq.trans (Nat.mul_comm _ _)⟩
  have htwo : k ∣ 2 := small_divisor_of_product hlarge hkm (by omega) (by omega)
  have hle := Nat.le_of_dvd (by decide : 0 < 2) htwo
  have he : k = 2 := by omega
  subst k
  have same : d = m := by omega
  subst d
  have hab := Nat.abundant_iff_sum_divisors.mp ha
  rw [hodd.coprime_two_left.sum_divisors_mul,
      show (∑ x ∈ (2 : ℕ).divisors, x) = 3 by decide] at hs
  omega

/-- Adding a new prime reduces a deficient core's divisor-sum excess calculation
to one linear equality in that prime. -/
theorem last_prime_excess {m q D h : ℕ}
    (hd : D + (∑ d ∈ (2*m).divisors, d) = 4*m)
    (hfinish : D*q + h = ∑ d ∈ (2*m).divisors, d)
    (hq : q.Prime) (hnew : ¬ q ∣ 2*m) :
    (∑ d ∈ (2*(m*q)).divisors, d) = 2*(2*(m*q)) + h := by
  have hc := (hq.coprime_iff_not_dvd.mpr hnew).symm
  have hqsum : (∑ d ∈ q.divisors, d) = q+1 := by
    rw [hq.divisors]
    simp [Ne.symm hq.ne_one, Nat.add_comm]
  rw [← Nat.mul_assoc 2 m q, hc.sum_divisors_mul, hqsum]
  calc
    _ = (∑ d ∈ (2*m).divisors, d)*q + (D*q+h) := by rw [hfinish]; ring
    _ = (D + (∑ d ∈ (2*m).divisors, d))*q + h := by ring
    _ = _ := by rw [hd]; ring

/-- The new prime preserves the lower bound on all prime factors of the odd cofactor. -/
theorem last_prime_cofactor {m q h : ℕ} (hm : Odd m) (hq : q.Prime)
    (hs : 3 < h) (hsmall : h < m) (hbound : h < q)
    (hlarge : ∀ p : ℕ, p.Prime → p ∣ m → h < p) :
    Odd (m*q) ∧ h < m*q ∧ ∀ p : ℕ, p.Prime → p ∣ m*q → h < p := by
  refine ⟨hm.mul (hq.odd_of_ne_two (by omega)),
    hsmall.trans_le (Nat.le_mul_of_pos_right _ hq.pos), ?_⟩
  intro p hp hpd
  rcases hp.dvd_mul.mp hpd with hpm | hpq
  · exact hlarge p hp hpm
  · have he := (hq.eq_one_or_self_of_dvd p hpq).resolve_left hp.ne_one
    simpa only [he] using hbound

/-- The proper-divisor part of the reduction holds unconditionally. -/
theorem proper_divisor_certificate : H1 := by
  intro m h hm hmOdd hlarge hsum
  exact proper_not_abundant_of_gap hm hmOdd hlarge hsum

theorem main : H1 → H2 → type_of% @OMA.S_mo_506281.main := by
  rintro certificate ⟨p, m, q, D, h, hp, hpOdd, hcube, hmOdd, hq, hnew,
    _hD, hthree, hsmall, hqbig, hlarge, hdef, hfinish⟩
  obtain ⟨hodd, hbound, hprimes⟩ := last_prime_cofactor hmOdd hq hthree hsmall hqbig hlarge
  have hsum := last_prime_excess hdef hfinish hq hnew
  have hproper : (∑ d ∈ (2 * (m * q)).properDivisors, d) = 2 * (m * q) + h := by
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self] at hsum
    omega
  have hgap : (∑ d ∈ (2 : ℕ).divisors, d) < h := by
    simpa only [show (∑ d ∈ (2 : ℕ).divisors, d) = 3 by decide] using hthree
  have hw := weird_of_prime_gap (by decide : (2 : ℕ) ≠ 0) hgap hprimes hproper
  refine ⟨p, 2 * (m * q), hp, hpOdd, hw.pos, ?_, hw, ?_⟩
  · obtain ⟨v, hv⟩ := hcube
    exact ⟨2 * (v * q), by rw [hv]; ring⟩
  · intro d hd hdw
    exact certificate (m * q) h hbound hodd hprimes hsum d hd hdw.1

end OMA.R_mo_506281_R2
