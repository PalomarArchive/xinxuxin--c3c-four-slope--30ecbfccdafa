module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! Logarithm enclosures for the mixed-modulus parameter table. -/
noncomputable section
open Real Finset
namespace Cond292.Mixed

set_option maxHeartbeats 3000000

lemma two :
    6931471805599453094172321/10^25 ≤ log (2) ∧
    log (2) ≤ 6931471805599453094172322/10^25 := by
  have hlo := Real.sum_range_le_log_div (x := 1/3) (by norm_num) (by norm_num) 28
  have hhi := Real.log_div_le_sum_range_add (x := 1/3) (by norm_num) (by norm_num) 28
  norm_num [Finset.sum_range_succ] at hlo hhi
  norm_num
  constructor <;> linarith only [hlo, hhi]

lemma mass43036 :
    -3146988660073896783648/10^20 ≤ log (10759/500000000000000000) ∧
    log (10759/500000000000000000) ≤ -3146988660073896783647/10^20 := by
  have hlo := Real.sum_range_le_log_div (x := 1961496876583/9590891407833) (by norm_num) (by norm_num) 16
  have hhi := Real.log_div_le_sum_range_add (x := 1961496876583/9590891407833) (by norm_num) (by norm_num) 16
  norm_num [Finset.sum_range_succ] at hlo hhi
  have hs := log_mul (show (0:ℝ) ≠ 10759/500000000000000000 by norm_num).symm
    (show (2:ℝ)^46 ≠ 0 by norm_num)
  rw [log_pow] at hs
  norm_num at hs
  norm_num
  constructor <;> linarith only [hlo, hhi, hs, two.1, two.2]

lemma mass1703785018878 :
    -1397580548070655119514/10^20 ≤ log (851892509439/1000000000000000000) ∧
    log (851892509439/1000000000000000000) ≤ -1397580548070655119513/10^20 := by
  have hlo := Real.sum_range_le_log_div (x := 3000442809887/10629837341137) (by norm_num) (by norm_num) 20
  have hhi := Real.log_div_le_sum_range_add (x := 3000442809887/10629837341137) (by norm_num) (by norm_num) 20
  norm_num [Finset.sum_range_succ] at hlo hhi
  have hs := log_mul (show (0:ℝ) ≠ 851892509439/1000000000000000000 by norm_num).symm
    (show (2:ℝ)^21 ≠ 0 by norm_num)
  rw [log_pow] at hs
  norm_num at hs
  norm_num
  constructor <;> linarith only [hlo, hhi, hs, two.1, two.2]

lemma mass999998296214938086 :
    -69314888434645866684/10^20 ≤ log (499999148107469043/1000000000000000000) ∧
    log (499999148107469043/1000000000000000000) ≤ -69314888434645866683/10^20 := by
  have hlo := Real.sum_range_le_log_div (x := 249999148107469043/749999148107469043) (by norm_num) (by norm_num) 23
  have hhi := Real.log_div_le_sum_range_add (x := 249999148107469043/749999148107469043) (by norm_num) (by norm_num) 23
  norm_num [Finset.sum_range_succ] at hlo hhi
  have hs := log_mul (show (0:ℝ) ≠ 499999148107469043/1000000000000000000 by norm_num).symm
    (show (2:ℝ)^2 ≠ 0 by norm_num)
  rw [log_pow] at hs
  norm_num at hs
  norm_num
  constructor <;> linarith only [hlo, hhi, hs, two.1, two.2]

lemma mass999999999941891384 :
    -69314718061805392542/10^20 ≤ log (124999999992736423/250000000000000000) ∧
    log (124999999992736423/250000000000000000) ≤ -69314718061805392541/10^20 := by
  have hlo := Real.sum_range_le_log_div (x := 62499999992736423/187499999992736423) (by norm_num) (by norm_num) 23
  have hhi := Real.log_div_le_sum_range_add (x := 62499999992736423/187499999992736423) (by norm_num) (by norm_num) 23
  norm_num [Finset.sum_range_succ] at hlo hhi
  have hs := log_mul (show (0:ℝ) ≠ 124999999992736423/250000000000000000 by norm_num).symm
    (show (2:ℝ)^2 ≠ 0 by norm_num)
  rw [log_pow] at hs
  norm_num at hs
  norm_num
  constructor <;> linarith only [hlo, hhi, hs, two.1, two.2]

lemma mass58108616 :
    -2426185434758409084349/10^20 ≤ log (7263577/250000000000000000) ∧
    log (7263577/250000000000000000) ≤ -2426185434758409084348/10^20 := by
  have hlo := Real.sum_range_le_log_div (x := 3801715250727/11431109781977) (by norm_num) (by norm_num) 23
  have hhi := Real.log_div_le_sum_range_add (x := 3801715250727/11431109781977) (by norm_num) (by norm_num) 23
  norm_num [Finset.sum_range_succ] at hlo hhi
  have hs := log_mul (show (0:ℝ) ≠ 7263577/250000000000000000 by norm_num).symm
    (show (2:ℝ)^36 ≠ 0 by norm_num)
  rw [log_pow] at hs
  norm_num at hs
  norm_num
  constructor <;> linarith only [hlo, hhi, hs, two.1, two.2]

lemma mass1986747724384069438 :
    -664818811866475749/10^20 ≤ log (993373862192034719/1000000000000000000) ∧
    log (993373862192034719/1000000000000000000) ≤ -664818811866475748/10^20 := by
  have hlo := Real.sum_range_le_log_div (x := 493373862192034719/1493373862192034719) (by norm_num) (by norm_num) 23
  have hhi := Real.log_div_le_sum_range_add (x := 493373862192034719/1493373862192034719) (by norm_num) (by norm_num) 23
  norm_num [Finset.sum_range_succ] at hlo hhi
  have hs := log_mul (show (0:ℝ) ≠ 993373862192034719/1000000000000000000 by norm_num).symm
    (show (2:ℝ)^1 ≠ 0 by norm_num)
  rw [log_pow] at hs
  norm_num at hs
  norm_num
  constructor <;> linarith only [hlo, hhi, hs, two.1, two.2]

lemma mass13252275615930562 :
    -501673317725773334039/10^20 ≤ log (6626137807965281/1000000000000000000) ∧
    log (6626137807965281/1000000000000000000) ≤ -501673317725773334038/10^20 := by
  have hlo := Real.sum_range_le_log_div (x := 2719887807965281/10532387807965281) (by norm_num) (by norm_num) 19
  have hhi := Real.log_div_le_sum_range_add (x := 2719887807965281/10532387807965281) (by norm_num) (by norm_num) 19
  norm_num [Finset.sum_range_succ] at hlo hhi
  have hs := log_mul (show (0:ℝ) ≠ 6626137807965281/1000000000000000000 by norm_num).symm
    (show (2:ℝ)^8 ≠ 0 by norm_num)
  rw [log_pow] at hs
  norm_num at hs
  norm_num
  constructor <;> linarith only [hlo, hhi, hs, two.1, two.2]

lemma mass4573775790 :
    -1989607394147187624124/10^20 ≤ log (457377579/200000000000000000) ∧
    log (457377579/200000000000000000) ≤ -1989607394147187624123/10^20 := by
  have hlo := Real.sum_range_le_log_div (x := 173769828667/1699648734917) (by norm_num) (by norm_num) 11
  have hhi := Real.log_div_le_sum_range_add (x := 173769828667/1699648734917) (by norm_num) (by norm_num) 11
  norm_num [Finset.sum_range_succ] at hlo hhi
  have hs := log_mul (show (0:ℝ) ≠ 457377579/200000000000000000 by norm_num).symm
    (show (2:ℝ)^29 ≠ 0 by norm_num)
  rw [log_pow] at hs
  norm_num at hs
  norm_num
  constructor <;> linarith only [hlo, hhi, hs, two.1, two.2]

lemma mass6626137807965281 :
    -570988035781767864981/10^20 ≤ log (6626137807965281/2000000000000000000) ∧
    log (6626137807965281/2000000000000000000) ≤ -570988035781767864980/10^20 := by
  have hlo := Real.sum_range_le_log_div (x := 2719887807965281/10532387807965281) (by norm_num) (by norm_num) 19
  have hhi := Real.log_div_le_sum_range_add (x := 2719887807965281/10532387807965281) (by norm_num) (by norm_num) 19
  norm_num [Finset.sum_range_succ] at hlo hhi
  have hs := log_mul (show (0:ℝ) ≠ 6626137807965281/2000000000000000000 by norm_num).symm
    (show (2:ℝ)^9 ≠ 0 by norm_num)
  rw [log_pow] at hs
  norm_num at hs
  norm_num
  constructor <;> linarith only [hlo, hhi, hs, two.1, two.2]

lemma mass1986747715236517858 :
    -664819272294918111/10^20 ≤ log (993373857618258929/1000000000000000000) ∧
    log (993373857618258929/1000000000000000000) ≤ -664819272294918110/10^20 := by
  have hlo := Real.sum_range_le_log_div (x := 493373857618258929/1493373857618258929) (by norm_num) (by norm_num) 23
  have hhi := Real.log_div_le_sum_range_add (x := 493373857618258929/1493373857618258929) (by norm_num) (by norm_num) 23
  norm_num [Finset.sum_range_succ] at hlo hhi
  have hs := log_mul (show (0:ℝ) ≠ 993373857618258929/1000000000000000000 by norm_num).symm
    (show (2:ℝ)^1 ≠ 0 by norm_num)
  rw [log_pow] at hs
  norm_num at hs
  norm_num
  constructor <;> linarith only [hlo, hhi, hs, two.1, two.2]

lemma mass6624438543098073 :
    -571013683947274067135/10^20 ≤ log (6624438543098073/2000000000000000000) ∧
    log (6624438543098073/2000000000000000000) ≤ -571013683947274067134/10^20 := by
  have hlo := Real.sum_range_le_log_div (x := 2718188543098073/10530688543098073) (by norm_num) (by norm_num) 19
  have hhi := Real.log_div_le_sum_range_add (x := 2718188543098073/10530688543098073) (by norm_num) (by norm_num) 19
  norm_num [Finset.sum_range_succ] at hlo hhi
  have hs := log_mul (show (0:ℝ) ≠ 6624438543098073/2000000000000000000 by norm_num).symm
    (show (2:ℝ)^9 ≠ 0 by norm_num)
  rw [log_pow] at hs
  norm_num at hs
  norm_num
  constructor <;> linarith only [hlo, hhi, hs, two.1, two.2]

lemma mass4630200404 :
    -1988381286654363456085/10^20 ≤ log (1157550101/500000000000000000) ∧
    log (1157550101/500000000000000000) ≤ -1988381286654363456084/10^20 := by
  have hlo := Real.sum_range_le_log_div (x := 926627948071/8556022479321) (by norm_num) (by norm_num) 11
  have hhi := Real.log_div_le_sum_range_add (x := 926627948071/8556022479321) (by norm_num) (by norm_num) 11
  norm_num [Finset.sum_range_succ] at hlo hhi
  have hs := log_mul (show (0:ℝ) ≠ 1157550101/500000000000000000 by norm_num).symm
    (show (2:ℝ)^29 ≠ 0 by norm_num)
  rw [log_pow] at hs
  norm_num at hs
  norm_num
  constructor <;> linarith only [hlo, hhi, hs, two.1, two.2]

lemma mass993375556826628456 :
    -69979366274168866646/10^20 ≤ log (124171944603328557/250000000000000000) ∧
    log (124171944603328557/250000000000000000) ≤ -69979366274168866645/10^20 := by
  have hlo := Real.sum_range_le_log_div (x := 61671944603328557/186671944603328557) (by norm_num) (by norm_num) 23
  have hhi := Real.log_div_le_sum_range_add (x := 61671944603328557/186671944603328557) (by norm_num) (by norm_num) 23
  norm_num [Finset.sum_range_succ] at hlo hhi
  have hs := log_mul (show (0:ℝ) ≠ 124171944603328557/250000000000000000 by norm_num).symm
    (show (2:ℝ)^2 ≠ 0 by norm_num)
  rw [log_pow] at hs
  norm_num at hs
  norm_num
  constructor <;> linarith only [hlo, hhi, hs, two.1, two.2]

lemma mass73067 :
    -3094054674703149026183/10^20 ≤ log (73067/2000000000000000000) ∧
    log (73067/2000000000000000000) ≤ -3094054674703149026182/10^20 := by
  have hlo := Real.sum_range_le_log_div (x := 1088746100263/8718140631513) (by norm_num) (by norm_num) 12
  have hhi := Real.log_div_le_sum_range_add (x := 1088746100263/8718140631513) (by norm_num) (by norm_num) 12
  norm_num [Finset.sum_range_succ] at hlo hhi
  have hs := log_mul (show (0:ℝ) ≠ 73067/2000000000000000000 by norm_num).symm
    (show (2:ℝ)^45 ≠ 0 by norm_num)
  rw [log_pow] at hs
  norm_num at hs
  norm_num
  constructor <;> linarith only [hlo, hhi, hs, two.1, two.2]

lemma mass4573659687 :
    -1989609932629154469587/10^20 ≤ log (4573659687/2000000000000000000) ∧
    log (4573659687/2000000000000000000) ≤ -1989609932629154469586/10^20 := by
  have hlo := Real.sum_range_le_log_div (x := 868730253863/8498124785113) (by norm_num) (by norm_num) 11
  have hhi := Real.log_div_le_sum_range_add (x := 868730253863/8498124785113) (by norm_num) (by norm_num) 11
  norm_num [Finset.sum_range_succ] at hlo hhi
  have hs := log_mul (show (0:ℝ) ≠ 4573659687/2000000000000000000 by norm_num).symm
    (show (2:ℝ)^29 ≠ 0 by norm_num)
  rw [log_pow] at hs
  norm_num at hs
  norm_num
  constructor <;> linarith only [hlo, hhi, hs, two.1, two.2]

lemma mass6624438541560205 :
    -571013683970489136460/10^20 ≤ log (1324887708312041/400000000000000000) ∧
    log (1324887708312041/400000000000000000) ≤ -571013683970489136459/10^20 := by
  have hlo := Real.sum_range_le_log_div (x := 543637708312041/2106137708312041) (by norm_num) (by norm_num) 19
  have hhi := Real.log_div_le_sum_range_add (x := 543637708312041/2106137708312041) (by norm_num) (by norm_num) 19
  norm_num [Finset.sum_range_succ] at hlo hhi
  have hs := log_mul (show (0:ℝ) ≠ 1324887708312041/400000000000000000 by norm_num).symm
    (show (2:ℝ)^9 ≠ 0 by norm_num)
  rw [log_pow] at hs
  norm_num at hs
  norm_num
  constructor <;> linarith only [hlo, hhi, hs, two.1, two.2]

lemma mass1699209864359 :
    -1397849438117956577759/10^20 ≤ log (1699209864359/2000000000000000000) ∧
    log (1699209864359/2000000000000000000) ≤ -1397849438117956577758/10^20 := by
  have hlo := Real.sum_range_le_log_div (x := 2982142191811/10611536723061) (by norm_num) (by norm_num) 20
  have hhi := Real.log_div_le_sum_range_add (x := 2982142191811/10611536723061) (by norm_num) (by norm_num) 20
  norm_num [Finset.sum_range_succ] at hlo hhi
  have hs := log_mul (show (0:ℝ) ≠ 1699209864359/2000000000000000000 by norm_num).symm
    (show (2:ℝ)^21 ≠ 0 by norm_num)
  rw [log_pow] at hs
  norm_num at hs
  norm_num
  constructor <;> linarith only [hlo, hhi, hs, two.1, two.2]

lemma mass1494832 :
    -2792215447054227996433/10^20 ≤ log (93427/125000000000000000) ∧
    log (93427/125000000000000000) ≤ -2792215447054227996432/10^20 := by
  have hlo := Real.sum_range_le_log_div (x := 2455082571303/10084477102553) (by norm_num) (by norm_num) 18
  have hhi := Real.log_div_le_sum_range_add (x := 2455082571303/10084477102553) (by norm_num) (by norm_num) 18
  norm_num [Finset.sum_range_succ] at hlo hhi
  have hs := log_mul (show (0:ℝ) ≠ 93427/125000000000000000 by norm_num).symm
    (show (2:ℝ)^41 ≠ 0 by norm_num)
  rw [log_pow] at hs
  norm_num at hs
  norm_num
  constructor <;> linarith only [hlo, hhi, hs, two.1, two.2]

lemma mass56540717 :
    -2428920726301587207014/10^20 ≤ log (56540717/2000000000000000000) ∧
    log (56540717/2000000000000000000) ≤ -2428920726301587207013/10^20 := by
  have hlo := Real.sum_range_le_log_div (x := 3596207592999/11225602124249) (by norm_num) (by norm_num) 22
  have hhi := Real.log_div_le_sum_range_add (x := 3596207592999/11225602124249) (by norm_num) (by norm_num) 22
  norm_num [Finset.sum_range_succ] at hlo hhi
  have hs := log_mul (show (0:ℝ) ≠ 56540717/2000000000000000000 by norm_num).symm
    (show (2:ℝ)^36 ≠ 0 by norm_num)
  rw [log_pow] at hs
  norm_num at hs
  norm_num
  constructor <;> linarith only [hlo, hhi, hs, two.1, two.2]

lemma mass993373857616764097 :
    -69979537328439929357/10^20 ≤ log (993373857616764097/2000000000000000000) ∧
    log (993373857616764097/2000000000000000000) ≤ -69979537328439929356/10^20 := by
  have hlo := Real.sum_range_le_log_div (x := 493373857616764097/1493373857616764097) (by norm_num) (by norm_num) 23
  have hhi := Real.log_div_le_sum_range_add (x := 493373857616764097/1493373857616764097) (by norm_num) (by norm_num) 23
  norm_num [Finset.sum_range_succ] at hlo hhi
  have hs := log_mul (show (0:ℝ) ≠ 993373857616764097/2000000000000000000 by norm_num).symm
    (show (2:ℝ)^2 ≠ 0 by norm_num)
  rw [log_pow] at hs
  norm_num at hs
  norm_num
  constructor <;> linarith only [hlo, hhi, hs, two.1, two.2]

lemma mass6624443173298477 :
    -571013614051557536283/10^20 ≤ log (6624443173298477/2000000000000000000) ∧
    log (6624443173298477/2000000000000000000) ≤ -571013614051557536282/10^20 := by
  have hlo := Real.sum_range_le_log_div (x := 2718193173298477/10530693173298477) (by norm_num) (by norm_num) 19
  have hhi := Real.log_div_le_sum_range_add (x := 2718193173298477/10530693173298477) (by norm_num) (by norm_num) 19
  norm_num [Finset.sum_range_succ] at hlo hhi
  have hs := log_mul (show (0:ℝ) ≠ 6624443173298477/2000000000000000000 by norm_num).symm
    (show (2:ℝ)^9 ≠ 0 by norm_num)
  rw [log_pow] at hs
  norm_num at hs
  norm_num
  constructor <;> linarith only [hlo, hhi, hs, two.1, two.2]

lemma mass993375556826701523 :
    -69979366274161511220/10^20 ≤ log (993375556826701523/2000000000000000000) ∧
    log (993375556826701523/2000000000000000000) ≤ -69979366274161511219/10^20 := by
  have hlo := Real.sum_range_le_log_div (x := 493375556826701523/1493375556826701523) (by norm_num) (by norm_num) 23
  have hhi := Real.log_div_le_sum_range_add (x := 493375556826701523/1493375556826701523) (by norm_num) (by norm_num) 23
  norm_num [Finset.sum_range_succ] at hlo hhi
  have hs := log_mul (show (0:ℝ) ≠ 993375556826701523/2000000000000000000 by norm_num).symm
    (show (2:ℝ)^2 ≠ 0 by norm_num)
  rw [log_pow] at hs
  norm_num at hs
  norm_num
  constructor <;> linarith only [hlo, hhi, hs, two.1, two.2]

lemma mass993373862192034719 :
    -69979536867861006690/10^20 ≤ log (993373862192034719/2000000000000000000) ∧
    log (993373862192034719/2000000000000000000) ≤ -69979536867861006689/10^20 := by
  have hlo := Real.sum_range_le_log_div (x := 493373862192034719/1493373862192034719) (by norm_num) (by norm_num) 23
  have hhi := Real.log_div_le_sum_range_add (x := 493373862192034719/1493373862192034719) (by norm_num) (by norm_num) 23
  norm_num [Finset.sum_range_succ] at hlo hhi
  have hs := log_mul (show (0:ℝ) ≠ 993373862192034719/2000000000000000000 by norm_num).symm
    (show (2:ℝ)^2 ≠ 0 by norm_num)
  rw [log_pow] at hs
  norm_num at hs
  norm_num
  constructor <;> linarith only [hlo, hhi, hs, two.1, two.2]

lemma sigmaA :
    -1335925588096848/10^20 ≤ log (999986640833353493/1000000000000000000) ∧
    log (999986640833353493/1000000000000000000) ≤ -1335925588096847/10^20 := by
  have hlo := Real.sum_range_le_log_div (x := 499986640833353493/1499986640833353493) (by norm_num) (by norm_num) 23
  have hhi := Real.log_div_le_sum_range_add (x := 499986640833353493/1499986640833353493) (by norm_num) (by norm_num) 23
  norm_num [Finset.sum_range_succ] at hlo hhi
  have hs := log_mul (show (0:ℝ) ≠ 999986640833353493/1000000000000000000 by norm_num).symm
    (show (2:ℝ)^1 ≠ 0 by norm_num)
  rw [log_pow] at hs
  norm_num at hs
  norm_num
  constructor <;> linarith only [hlo, hhi, hs, two.1, two.2]

lemma sigmaB :
    1335907741363497/10^20 ≤ log (1000013359166646507/1000000000000000000) ∧
    log (1000013359166646507/1000000000000000000) ≤ 1335907741363498/10^20 := by
  have hlo := Real.sum_range_le_log_div (x := 13359166646507/2000013359166646507) (by norm_num) (by norm_num) 2
  have hhi := Real.log_div_le_sum_range_add (x := 13359166646507/2000013359166646507) (by norm_num) (by norm_num) 2
  norm_num [Finset.sum_range_succ] at hlo hhi
  norm_num
  constructor <;> linarith only [hlo, hhi]

lemma sigmaW :
    67361048545482791107/10^20 ≤ log (61290806835426599/31250000000000000) ∧
    log (61290806835426599/31250000000000000) ≤ 67361048545482791108/10^20 := by
  have hlo := Real.sum_range_le_log_div (x := 30040806835426599/92540806835426599) (by norm_num) (by norm_num) 22
  have hhi := Real.log_div_le_sum_range_add (x := 30040806835426599/92540806835426599) (by norm_num) (by norm_num) 22
  norm_num [Finset.sum_range_succ] at hlo hhi
  norm_num
  constructor <;> linarith only [hlo, hhi]

lemma sigmaQ :
    71230949567765167702/10^20 ≤ log (63709193164573401/31250000000000000) ∧
    log (63709193164573401/31250000000000000) ≤ 71230949567765167703/10^20 := by
  have hlo := Real.sum_range_le_log_div (x := 1209193164573401/126209193164573401) (by norm_num) (by norm_num) 5
  have hhi := Real.log_div_le_sum_range_add (x := 1209193164573401/126209193164573401) (by norm_num) (by norm_num) 5
  norm_num [Finset.sum_range_succ] at hlo hhi
  have hs := log_mul (show (0:ℝ) ≠ 63709193164573401/62500000000000000 by norm_num).symm
    (show (2:ℝ)^1 ≠ 0 by norm_num)
  rw [log_pow] at hs
  norm_num at hs
  norm_num
  constructor <;> linarith only [hlo, hhi, hs, two.1, two.2]

lemma sigmaD :
    162480492082954020418/10^20 ≤ log (1015485688006527437/200000000000000000) ∧
    log (1015485688006527437/200000000000000000) ≤ 162480492082954020419/10^20 := by
  have hlo := Real.sum_range_le_log_div (x := 215485688006527437/1815485688006527437) (by norm_num) (by norm_num) 12
  have hhi := Real.log_div_le_sum_range_add (x := 215485688006527437/1815485688006527437) (by norm_num) (by norm_num) 12
  norm_num [Finset.sum_range_succ] at hlo hhi
  have hs := log_mul (show (0:ℝ) ≠ 1015485688006527437/800000000000000000 by norm_num).symm
    (show (2:ℝ)^2 ≠ 0 by norm_num)
  rw [log_pow] at hs
  norm_num at hs
  norm_num
  constructor <;> linarith only [hlo, hhi, hs, two.1, two.2]

lemma sigmaJ :
    -37438016594519136/10^20 ≤ log (199925137981112880257169238925551579/200000000000000000000000000000000000) ∧
    log (199925137981112880257169238925551579/200000000000000000000000000000000000) ≤ -37438016594519135/10^20 := by
  have hlo := Real.sum_range_le_log_div
    (x := 99925137981112880257169238925551579/299925137981112880257169238925551579)
    (by norm_num) (by norm_num) 23
  have hhi := Real.log_div_le_sum_range_add
    (x := 99925137981112880257169238925551579/299925137981112880257169238925551579)
    (by norm_num) (by norm_num) 23
  norm_num [Finset.sum_range_succ] at hlo hhi
  have hs := log_mul (show (0:ℝ) ≠ 199925137981112880257169238925551579/200000000000000000000000000000000000 by norm_num).symm
    (show (2:ℝ)^1 ≠ 0 by norm_num)
  rw [log_pow] at hs
  norm_num at hs
  norm_num
  constructor <;> linarith only [hlo, hhi, hs, two.1, two.2]

end Cond292.Mixed
