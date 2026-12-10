import Mathlib

/-! The circular two-choice model with fixed increments and a fixed vacancy.
The circle uses residues modulo the number of spots. -/

abbrev FixedFiberParking.Spot (n : Nat) := ZMod (n + 1)

def FixedFiberParking.Increment (n : Nat) := {k : Nat // 1 ≤ k ∧ k ≤ n}

abbrev FixedFiberParking.Choices (n : Nat) :=
  Fin n → FixedFiberParking.Spot n × FixedFiberParking.Spot n

def FixedFiberParking.orbit (n : Nat) (start : FixedFiberParking.Spot n) :
    Fin (n + 1) ≃ FixedFiberParking.Spot n :=
  (ZMod.finEquiv (n + 1)).toEquiv.trans (Equiv.addRight start)

def FixedFiberParking.freeOffsets (n : Nat)
    (occupied : Finset (FixedFiberParking.Spot n))
    (start : FixedFiberParking.Spot n) : Finset (Fin (n + 1)) :=
  Finset.univ.filter fun r => FixedFiberParking.orbit n start r ∉ occupied

def FixedFiberParking.firstFreeOffset (n : Nat)
    (occupied : Finset (FixedFiberParking.Spot n))
    (start : FixedFiberParking.Spot n) : Fin (n + 1) :=
  if h : (FixedFiberParking.freeOffsets n occupied start).Nonempty then
    (FixedFiberParking.freeOffsets n occupied start).min' h
  else 0

/-- Scan clockwise starting with the given spot itself. -/
def FixedFiberParking.firstFree (n : Nat) (occupied : List (FixedFiberParking.Spot n))
    (start : FixedFiberParking.Spot n) : FixedFiberParking.Spot n :=
  FixedFiberParking.orbit n start
    (FixedFiberParking.firstFreeOffset n occupied.toFinset start)

/-- Try the anchor first, then scan from the second choice. -/
def FixedFiberParking.actualStep (n : Nat)
    (occupied : List (FixedFiberParking.Spot n))
    (choices : FixedFiberParking.Spot n × FixedFiberParking.Spot n) : FixedFiberParking.Spot n :=
  if choices.1 ∈ occupied then FixedFiberParking.firstFree n occupied choices.2
  else choices.1

def FixedFiberParking.oneStep (n : Nat) (occupied : List (FixedFiberParking.Spot n))
    (anchor : FixedFiberParking.Spot n) : FixedFiberParking.Spot n :=
  FixedFiberParking.firstFree n occupied anchor

def FixedFiberParking.parkFrom {n : Nat} {α : Type}
    (step : List (FixedFiberParking.Spot n) → α → FixedFiberParking.Spot n)
    (occupied : List (FixedFiberParking.Spot n)) : List α → List (FixedFiberParking.Spot n)
  | [] => []
  | p :: ps =>
      let q := step occupied p
      q :: FixedFiberParking.parkFrom step (q :: occupied) ps

def FixedFiberParking.actualVacancy (n : Nat) (choices : FixedFiberParking.Choices n) :
    FixedFiberParking.Spot n :=
  let landings := FixedFiberParking.parkFrom (FixedFiberParking.actualStep n) [] (List.ofFn choices)
  FixedFiberParking.firstFree n landings 0

def FixedFiberParking.oneVacancy (n : Nat) (anchors : Fin n → FixedFiberParking.Spot n) :
    FixedFiberParking.Spot n :=
  let landings := FixedFiberParking.parkFrom (FixedFiberParking.oneStep n) [] (List.ofFn anchors)
  FixedFiberParking.firstFree n landings 0

def FixedFiberParking.Fiber (n : Nat)
    (increments : Fin n → FixedFiberParking.Increment n) (j : FixedFiberParking.Spot n) :=
  {choices : FixedFiberParking.Choices n //
    (∀ i, ((choices i).2 - (choices i).1).val = (increments i).val) ∧
    FixedFiberParking.actualVacancy n choices = j}

def FixedFiberParking.linearSeek : Nat → List Nat → Nat → Nat
  | 0, _, p => p
  | fuel + 1, occupied, p =>
      if p ∈ occupied then FixedFiberParking.linearSeek fuel occupied (p + 1) else p

def FixedFiberParking.linearStep (occupied : List Nat) (p : Nat) : Nat :=
  FixedFiberParking.linearSeek occupied.length occupied p

def FixedFiberParking.linearParkFrom (occupied : List Nat) : List Nat → List Nat
  | [] => []
  | p :: ps =>
      let q := FixedFiberParking.linearStep occupied p
      q :: FixedFiberParking.linearParkFrom (q :: occupied) ps

/-- The preference list and all its landing spots lie in the linear street. -/
def FixedFiberParking.ClassicalPF (n : Nat) :=
  {p : List Nat // p.length = n ∧
    (∀ x ∈ p, 1 ≤ x ∧ x ≤ p.length) ∧
    (∀ x ∈ FixedFiberParking.linearParkFrom [] p, 1 ≤ x ∧ x ≤ p.length)}

/-- Rotate the anchor-only run to vacancy j, then cut the circle there. -/
def FixedFiberParking.forwardPreferences (n : Nat) (j : FixedFiberParking.Spot n)
    (choices : FixedFiberParking.Choices n) : List Nat :=
  let anchors := fun i => (choices i).1
  let shift := j - FixedFiberParking.oneVacancy n anchors
  (List.ofFn (fun i => anchors i + shift)).map (fun x => (x - j).val)

def wishpool_target_prop : Prop :=
  ∀ (n : Nat), 1 ≤ n →
    ∀ (increments : Fin n → FixedFiberParking.Increment n)
      (j : FixedFiberParking.Spot n),
      ∃ forward : FixedFiberParking.Fiber n increments j → FixedFiberParking.ClassicalPF n,
        Function.Bijective forward ∧
          ∀ choices, (forward choices).val =
            FixedFiberParking.forwardPreferences n j choices.val
