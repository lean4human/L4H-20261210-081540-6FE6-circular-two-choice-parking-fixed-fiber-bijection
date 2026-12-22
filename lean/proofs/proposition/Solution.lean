-- trureturing-ref: 1161e97e2525bf5f234321685d4420c8c52f30a4
import Target
import D5.S3.Combinatorics.Parking.CircularTwoChoiceParkingBijection

open D5.S3.Combinatorics.CircularTwoChoiceParkingBijection

private def parkingPair {n : Nat} (choice : ActualChoice n) : Spot n × Spot n :=
  (choice.anchor, choice.second)

private theorem parkingRuns {n : Nat} (occupied : List (Spot n))
    (choices : List (ActualChoice n)) :
    FixedFiberParking.parkFrom (FixedFiberParking.actualStep n) occupied
        (choices.map parkingPair) =
      parkFrom (actualStep n) occupied choices := by
  induction choices generalizing occupied with
  | nil => rfl
  | cons q qs ih =>
      have step_eq : FixedFiberParking.actualStep n occupied (parkingPair q) =
          actualStep n occupied q := rfl
      simp only [List.map_cons, FixedFiberParking.parkFrom, parkFrom, step_eq, ih]

private theorem parkingVacancies (n : Nat) (choices : ActualPreferences n) :
    FixedFiberParking.actualVacancy n (fun i => parkingPair (choices i)) =
      actualEmpty n choices := by
  have list_eq : List.ofFn (fun i => parkingPair (choices i)) =
      (List.ofFn choices).map parkingPair := by
    apply List.ext_get
    · simp
    · intro i hi hj
      simp
  change FixedFiberParking.firstFree n
      (FixedFiberParking.parkFrom (FixedFiberParking.actualStep n) []
        (List.ofFn (fun i => parkingPair (choices i)))) 0 =
    FixedFiberParking.firstFree n (parkFrom (actualStep n) [] (List.ofFn choices)) 0
  rw [list_eq, parkingRuns]

private theorem parkingOneRuns {n : Nat} (occupied anchors : List (Spot n)) :
    FixedFiberParking.parkFrom (FixedFiberParking.oneStep n) occupied anchors =
      parkFrom (oneStep n) occupied anchors := by
  induction anchors generalizing occupied with
  | nil => rfl
  | cons q qs ih =>
      have step_eq : FixedFiberParking.oneStep n occupied q = oneStep n occupied q := rfl
      simp only [FixedFiberParking.parkFrom, parkFrom, step_eq, ih]

/-- The target's anchor-only vacancy is the upstream one. -/
private theorem parkingOneVacancy (n : Nat) (anchors : Fin n → Spot n) :
    FixedFiberParking.oneVacancy n anchors = oneEmpty n anchors := by
  change FixedFiberParking.firstFree n
      (FixedFiberParking.parkFrom (FixedFiberParking.oneStep n) [] (List.ofFn anchors)) 0 =
    FixedFiberParking.firstFree n (parkFrom (oneStep n) [] (List.ofFn anchors)) 0
  rw [parkingOneRuns]

private def parkingUpstreamChoices {n : Nat} {increments : IncrementMatrix n} {j : Spot n}
    (choices : FixedFiberParking.Fiber n increments j) : ActualPreferences n := fun i =>
  { anchor := (choices.val i).1
    second := (choices.val i).2
    distinct := by
      intro h
      have increment_eq := choices.property.1 i
      rw [h, sub_self, ZMod.val_zero] at increment_eq
      have positive := (increments i).property.1
      omega }

private theorem parkingChoice_eta {n : Nat} (q : ActualChoice n) :
    (⟨q.anchor, q.second, q.distinct⟩ : ActualChoice n) = q := by
  cases q
  rfl

/-- Identify the published ordered pairs with the upstream ordered-choice records. -/
private def parkingFiberTransport (n : Nat) (increments : IncrementMatrix n) (j : Spot n) :
    FixedFiberParking.Fiber n increments j ≃ FixedActualFiber n increments j where
  toFun choices := by
    let actual := parkingUpstreamChoices choices
    refine ⟨actual, ?_, ?_⟩
    · funext i
      apply Subtype.ext
      exact choices.property.1 i
    · have pairs_eq : (fun i => parkingPair (actual i)) = choices.val := by
        funext i
        exact Prod.ext rfl rfl
      rw [← parkingVacancies n actual, pairs_eq]
      exact choices.property.2
  invFun choices := by
    refine ⟨fun i => parkingPair (choices.val i), ?_, ?_⟩
    · intro i
      exact congrArg Subtype.val (congrFun choices.property.1 i)
    · exact (parkingVacancies n choices.val).trans choices.property.2
  left_inv choices := by
    apply Subtype.ext
    funext i
    exact Prod.ext rfl rfl
  right_inv choices := by
    apply Subtype.ext
    funext i
    exact parkingChoice_eta (choices.val i)

/-- With enough fuel, the target scan returns the first unoccupied position. -/
private theorem parkingSeekToFirstFree (occupied : List Nat) (q : Nat) (free : q ∉ occupied)
    (fuel p : Nat) (lower : p ≤ q) (bound : q ≤ p + fuel)
    (before : ∀ r, p ≤ r → r < q → r ∈ occupied) :
    FixedFiberParking.linearSeek fuel occupied p = q := by
  induction fuel generalizing p with
  | zero =>
      have hp : p = q := by omega
      simpa only [FixedFiberParking.linearSeek] using hp
  | succ fuel ih =>
      by_cases hp : p = q
      · subst p
        simp only [FixedFiberParking.linearSeek, ite_eq_right free]
      · have hlt : p < q := by omega
        rw [FixedFiberParking.linearSeek, ite_eq_left (before p le_rfl hlt)]
        exact ih (p + 1) (by omega) (by omega) (fun r hr => before r (by omega))

open D5.S0.Certificates.Combinatorics.UnitIntervalParkingFoata
  (parkStep parkStep_spec le_parkStep) in
private theorem parkingLinearStep (occupied : List Nat) (p : Nat) :
    FixedFiberParking.linearStep occupied p = parkStep occupied p := by
  let q := parkStep occupied p
  have spec := parkStep_spec occupied p
  have free : q ∉ occupied := spec.1
  have lower : p ≤ q := le_parkStep occupied p
  have before : ∀ r, p ≤ r → r < q → r ∈ occupied := by
    intro r hpr hrq
    change r < parkStep occupied p at hrq
    exact spec.2 r hpr hrq
  -- Each position skipped by the scan consumes a distinct occupied slot.
  have subset : Finset.Ico p q ⊆ occupied.toFinset := by
    intro r hr
    obtain ⟨hpr, hrq⟩ := Finset.mem_Ico.mp hr
    exact List.mem_toFinset.mpr (before r hpr hrq)
  have intervalCard : q - p ≤ occupied.toFinset.card := by
    simpa using Finset.card_le_card subset
  have occupiedCard : occupied.toFinset.card ≤ occupied.length := by
    exact List.toFinset_card_le occupied
  have bound : q ≤ p + occupied.length := by omega
  exact parkingSeekToFirstFree occupied q free occupied.length p lower bound before

private theorem parkingLinearRuns (occupied preferences : List Nat) :
    FixedFiberParking.linearParkFrom occupied preferences =
      D5.S0.Certificates.Combinatorics.UnitIntervalParkingFoata.parkFrom
        occupied preferences := by
  induction preferences generalizing occupied with
  | nil => rfl
  | cons p ps ih =>
      simp only [FixedFiberParking.linearParkFrom,
        D5.S0.Certificates.Combinatorics.UnitIntervalParkingFoata.parkFrom,
        parkingLinearStep, ih]

/-- Identify the classical parking functions by their unchanged preference lists. -/
private def parkingClassicalTransport (n : Nat) :
    ClassicalPF n ≃ FixedFiberParking.ClassicalPF n where
  toFun p := by
    refine ⟨p.val, p.property.1, p.property.2.1, ?_⟩
    rw [parkingLinearRuns]
    simpa only [D5.S0.Certificates.Combinatorics.UnitIntervalParkingFoata.spots]
      using p.property.2.2
  invFun p := by
    refine ⟨p.val, p.property.1, p.property.2.1, ?_⟩
    change ∀ x ∈ D5.S0.Certificates.Combinatorics.UnitIntervalParkingFoata.parkFrom [] p.val,
      1 ≤ x ∧ x ≤ p.val.length
    rw [← parkingLinearRuns]
    exact p.property.2.2
  left_inv p := Subtype.ext rfl
  right_inv p := Subtype.ext rfl

theorem wishpool_solution : wishpool_target_prop := by
  intro n hn increments j
  let transport := parkingFiberTransport n increments j
  let upstream := fixedFiberEquiv n increments j
  let classical := parkingClassicalTransport n
  have bijective : Function.Bijective upstream :=
    D5.S3.Combinatorics.CircularTwoChoiceParkingBijection.result n hn increments j
  refine ⟨fun a => classical (upstream (transport a)),
    classical.bijective.comp (bijective.comp transport.bijective), ?_⟩
  intro a
  unfold FixedFiberParking.forwardPreferences
  dsimp only
  rw [parkingOneVacancy]
  rfl
