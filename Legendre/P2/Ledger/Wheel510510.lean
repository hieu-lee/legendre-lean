import Legendre.P2.Ledger.Wheel510510.Block15

namespace Legendre.P2.Ledger

private structure Checked (k a n c result : ℕ) : Prop where
  eq : wheel510510Walk k a n c = some result

private theorem join {k a n c middle result : ℕ}
    (left : Checked k a (n/2) c middle)
    (right : Checked k (a+n/2) (n-n/2) middle result) :
    Checked (k+1) a n c result := by
  let step (x : Option ℕ) := match x with
    | none => none
    | some next => wheel510510Walk k (a+n/2) (n-n/2) next
  exact ⟨(congrArg step left.eq).trans right.eq⟩

private theorem checkedWheel : Checked 12 0 510510 0 92160 := by
  exact @join 11 0 510510 0 46080 92160
    (@join 10 0 255255 0 23039 46080
      (@join 9 0 127627 0 11520 23039
        (@join 8 0 63813 0 5760 11520
          (⟨wheel510510Block0⟩)
          (⟨wheel510510Block1⟩))
        (@join 8 63813 63814 11520 17280 23039
          (⟨wheel510510Block2⟩)
          (⟨wheel510510Block3⟩)))
      (@join 9 127627 127628 23039 34559 46080
        (@join 8 127627 63814 23039 28800 34559
          (⟨wheel510510Block4⟩)
          (⟨wheel510510Block5⟩))
        (@join 8 191441 63814 34559 40320 46080
          (⟨wheel510510Block6⟩)
          (⟨wheel510510Block7⟩))))
    (@join 10 255255 255255 46080 69120 92160
      (@join 9 255255 127627 46080 57600 69120
        (@join 8 255255 63813 46080 51840 57600
          (⟨wheel510510Block8⟩)
          (⟨wheel510510Block9⟩))
        (@join 8 319068 63814 57600 63360 69120
          (⟨wheel510510Block10⟩)
          (⟨wheel510510Block11⟩)))
      (@join 9 382882 127628 69120 80640 92160
        (@join 8 382882 63814 69120 74880 80640
          (⟨wheel510510Block12⟩)
          (⟨wheel510510Block13⟩))
        (@join 8 446696 63814 80640 86399 92160
          (⟨wheel510510Block14⟩)
          (⟨wheel510510Block15⟩))))

private theorem totient_of_checked {M φ k : ℕ} {lo hi : ℤ}
    (h : devTree M φ lo hi k 0 M 0 = some φ) : Nat.totient M = φ := by
  have hzero : wcount M 0 = 0 := by simp [wcount]
  have hc := (devTree_sound M φ lo hi k 0 M 0 φ h hzero.symm).2
  have he : wcount M M = Nat.totient M := by
    simpa only [Nat.mul_one, Nat.add_zero, hzero] using wcount_period M 1 0
  exact he.symm.trans (by simpa only [Nat.zero_add] using hc.symm)

theorem phi510510 : Nat.totient 510510 = 92160 :=
  @totient_of_checked 510510 92160 12 (-2776560) 2684400 checkedWheel.eq

theorem wheel_510510 :
    devTree 510510 (Nat.totient 510510) (-2776560) 2684400 12 0 510510 0 =
      some (Nat.totient 510510) := by
  let statement (φ : ℕ) := devTree 510510 φ (-2776560) 2684400 12 0 510510 0 = some φ
  exact (congrArg statement phi510510).mpr checkedWheel.eq

end Legendre.P2.Ledger
