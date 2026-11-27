import Conjectures.CaioloFerroniHosterFlagPolynomials

/-! Rank-five inverse KL coefficients as linear combinations of proper flat-flag counts.
Ranks in a flag are in descending order, as in the upstream construction.
The finite identity at the end proves the strict sign for an entire parameter range. -/
namespace BadalovFamily
open CaioloFerroniHoster

set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

def constant (f : List ℕ → ℝ) : ℝ :=
    f []
    - f [1]
    + f [2, 1]
    - f [3, 2, 1]
    + f [4, 3, 2, 1]
    - f [4, 2, 1]
    + f [3, 1]
    - f [4, 3, 1]
    + f [4, 1]
    - f [2]
    + f [3, 2]
    - f [4, 3, 2]
    + f [4, 2]
    - f [3]
    + f [4, 3]
    - f [4]

def linear (f : List ℕ → ℝ) : ℝ :=
    0 - f [1]
    + f [2, 1]
    - f [3, 2, 1]
    + f [3, 1]
    + f [4, 3, 2]
    - f [4, 2]
    - f [4, 3]
    + f [4]

def quadratic (f : List ℕ → ℝ) : ℝ :=
    f [2, 1]
    - f [4, 1]
    - f [2]
    - f [3, 2]
    + f [4, 2]
    + f [3]

private theorem constant_polynomial (q : ℝ) : constant (coalescedFlag q) =
      (1 : ℝ) * q ^ 22 + (5/2 : ℝ) * q ^ 21 + (9/2 : ℝ) * q ^ 20 +
      (43/6 : ℝ) * q ^ 19 + (55/6 : ℝ) * q ^ 18 + (55/6 : ℝ) * q ^ 17 +
      (269/24 : ℝ) * q ^ 16 + (49/6 : ℝ) * q ^ 15 + (23/3 : ℝ) * q ^ 14 +
      (31/6 : ℝ) * q ^ 13 + (9/4 : ℝ) * q ^ 12 + (5/6 : ℝ) * q ^ 11 +
      (5/6 : ℝ) * q ^ 10 + (-7/6 : ℝ) * q ^ 9 + (7/24 : ℝ) * q ^ 8 +
      (-1/6 : ℝ) * q ^ 7 + (1/3 : ℝ) * q ^ 6 + (1/3 : ℝ) * q ^ 5 +
      (-1/4 : ℝ) * q ^ 4 := by
  simp only [constant, flagPolynomialEmpty, flagPolynomial1, flagPolynomial21, flagPolynomial321,
    flagPolynomial4321, flagPolynomial421, flagPolynomial31, flagPolynomial431,
    flagPolynomial41, flagPolynomial2, flagPolynomial32, flagPolynomial432,
    flagPolynomial42, flagPolynomial3, flagPolynomial43, flagPolynomial4]
  ring

private theorem linear_polynomial (q : ℝ) : linear (coalescedFlag q) =
      (3 : ℝ) * q ^ 21 + (13/2 : ℝ) * q ^ 20 + (12 : ℝ) * q ^ 19 +
      (35/2 : ℝ) * q ^ 18 + (43/2 : ℝ) * q ^ 17 + (197/8 : ℝ) * q ^ 16 +
      (47/2 : ℝ) * q ^ 15 + (43/2 : ℝ) * q ^ 14 + (19 : ℝ) * q ^ 13 +
      (49/4 : ℝ) * q ^ 12 + (11 : ℝ) * q ^ 11 + (11/2 : ℝ) * q ^ 10 +
      (5/2 : ℝ) * q ^ 9 + (27/8 : ℝ) * q ^ 8 + (1/2 : ℝ) * q ^ 7 +
      (1/2 : ℝ) * q ^ 6 + (1 : ℝ) * q ^ 5 + (-3/4 : ℝ) * q ^ 4 := by
  simp only [linear, flagPolynomial1, flagPolynomial21, flagPolynomial321, flagPolynomial31,
    flagPolynomial432, flagPolynomial42, flagPolynomial43, flagPolynomial4]
  ring

private theorem quadratic_polynomial (q : ℝ) : quadratic (coalescedFlag q) =
      (1/2 : ℝ) * q ^ 21 + (2 : ℝ) * q ^ 20 + (29/6 : ℝ) * q ^ 19 +
      (28/3 : ℝ) * q ^ 18 + (34/3 : ℝ) * q ^ 17 + (173/12 : ℝ) * q ^ 16 +
      (40/3 : ℝ) * q ^ 15 + (89/6 : ℝ) * q ^ 14 + (71/6 : ℝ) * q ^ 13 +
      (10 : ℝ) * q ^ 12 + (49/6 : ℝ) * q ^ 11 + (17/3 : ℝ) * q ^ 10 +
      (8/3 : ℝ) * q ^ 9 + (49/12 : ℝ) * q ^ 8 + (2/3 : ℝ) * q ^ 7 +
      (7/6 : ℝ) * q ^ 6 + (2/3 : ℝ) * q ^ 5 + (-1/2 : ℝ) * q ^ 4 := by
  simp only [quadratic, flagPolynomial21, flagPolynomial41, flagPolynomial2, flagPolynomial32,
    flagPolynomial42, flagPolynomial3]
  ring

private def horner (x : ℝ) : List ℕ → ℝ
  | [] => 0
  | k :: ks => (k : ℝ) + x * horner x ks

private theorem horner_nonneg (x : ℝ) (hx : 0 ≤ x) (cs : List ℕ) :
    0 ≤ horner x cs := by
  induction cs with
  | nil => exact le_rfl
  | cons k ks ih =>
    exact add_nonneg (Nat.cast_nonneg k) (mul_nonneg hx ih)

private def shiftCoeffs : List ℕ :=
  [43703371940226866757521830807639169197320035358474240, 255749004852918040567214022347770697035327355718991872,
   514693008240003890969903845708795701667827608440537088, 590450255630490232314105811488161729751765744841916416,
   461998590459731707946726025431479935362381855136940032, 269924132609428962075384737255111483569435101394501632,
   124295983816795531810559411800355629523508470069620736, 46748080073129815592960226477339226168290467044262400,
   14725163442424023727142657965338599540339310871855364, 3957140720952658747080257125188869366367219212399520,
   920139041714894683084064881378500514696963251213544, 187181176366226643252276494083558608682585877598112,
   33605909419086283788553873208716807554327007531796, 5362694028100696403613719337640333432118225384448,
   764995074632479279417740932092724488666050281308, 98011705535945960567279320509386739891651742200,
   11321421206391537382548670212666295969738853965, 1182696690079359041573869799969688618043086792,
   112013896932997959636883757737648192813207176, 9636904110358804025805773439735377001854836,
   754223591091751825128827688800841029903012, 53752130867657915572485152690876650997660,
   3490423247432823442318275851649592817496, 206550128437235498838822679670699647104,
   11136331463168974802471043654469295374, 546708786861702959507859086120451216,
   24412452339829934791643891403786256, 990048041119647821206392668585376,
   36393515183137230930745709024024, 1209504121085562921005695588208,
   36226214679133947611366409916, 974009766963463201104445992,
   23395449615345599693481809, 499057720340332241816376,
   9385118775297905027696, 154181009721127701132,
   2187275261234824080, 26398019877848468,
   265713616410128, 2170264335936,
   13817801328, 64335216,
   194832, 288]

private theorem shifted_positive (s : ℝ) (hs : 0 ≤ s) :
    0 < horner s shiftCoeffs := by
  change 0 < (43703371940226866757521830807639169197320035358474240 : ℝ) + s * horner s _
  exact add_pos_of_pos_of_nonneg (by norm_num) (mul_nonneg hs (horner_nonneg s hs _))

private theorem shifted_identity (s : ℝ) :
    576 * (constant (coalescedFlag (16+s)) * quadratic (coalescedFlag (16+s)) -
      linear (coalescedFlag (16+s)) ^ 2) = horner s shiftCoeffs := by
  rw [constant_polynomial, linear_polynomial, quadratic_polynomial]
  simp only [shiftCoeffs, horner]
  ring

theorem negative_defect (q : ℝ) (hq : 16 ≤ q) :
    linear (coalescedFlag q) ^ 2 < constant (coalescedFlag q) * quadratic (coalescedFlag q) := by
  have hs : 0 ≤ q - 16 := by linarith
  have hid := shifted_identity (q-16)
  rw [show 16+(q-16) = q by ring] at hid
  have h := shifted_positive (q-16) hs
  linarith

private def scaled_bound_coeffs : List ℕ :=
  [5939885099557954466659596149279014245394763595928043520, 15458281889899558980629293156745218711712666716697788416,
   19636184581865877536334100764527427667778182951502610432, 16223554117306963288404518600733514496547692137332867072,
   9801869526871998813255209900899875432695659843263922176, 4616246094390011721540669273583050190280882549101166592,
   1764062703166574622684940376335567947443905722566885376, 562213436727844060109516774152469507867906873372375040,
   152429903767382403937269946569614718640986978910357200, 35686638312602140791845494161290323556715077150491452,
   7298385492122172985222855463956549281162577227327696, 1315829075491059399282390388941871210272512915603664,
   210670383260390753626117999466545344766576665874608, 30130970709146414085933202963103569008365473741908,
   3868325426458290637975891085803545562731813281352, 447546203940124785606070685218420976003128411080,
   46809925919388347319535734653631503810102788644, 4437382552799083054968635146950512995599134967,
   382003258912064270534643431941945072306153512, 29909255932233273683718844635593592775015344,
   2132026324347989628596795748711564954662424, 138450102259607683753662689708135706579864,
   8192103895601660363215254455105880353136, 441582037250763148775027858987806255920,
   21670841839822108033377712784700584304, 967249573250044442632353013804836174,
   39206009225413290452693581764286128, 1440308853314866252884978353070288,
   47834792568329424408775059308712, 1431651260190548788123600374948,
   38461916578788898436319152184, 923060872411566007185327528,
   19672574951754799006143132, 369610012391231298404079,
   6066135189359591522040, 85970035573417063728,
   1036487446908365520, 10421813657919600,
   85029138723600, 540766250208,
   2514928320, 7607376,
   11232]

theorem scaled_bound (q : ℝ) (hq : 16 ≤ q) :
    q * linear (coalescedFlag q) ^ 2 < 18 * (constant (coalescedFlag q) * quadratic (coalescedFlag q)) := by
  let s := q - 16
  have hs : 0 ≤ s := sub_nonneg.mpr hq
  have heq : q = 16 + s := by dsimp [s]; ring
  have hid : 576 * (18 * (constant (coalescedFlag q) * quadratic (coalescedFlag q)) - q * linear (coalescedFlag q) ^ 2) = horner s scaled_bound_coeffs := by
    rw [constant_polynomial, linear_polynomial, quadratic_polynomial, heq]
    simp only [scaled_bound_coeffs, horner]
    ring
  have hpos : 0 < horner s scaled_bound_coeffs := by
    change 0 < (5939885099557954466659596149279014245394763595928043520 : ℝ) + s * horner s _
    exact add_pos_of_pos_of_nonneg (by norm_num) (mul_nonneg hs (horner_nonneg s hs _))
  linarith

private def quadratic_pos_coeffs : List ℕ :=
  [7201242665594443620113448960, 9333000900827237142951886848,
   5760152666980965304356126720, 2251630310609544658355140608,
   625400670131507780868101856, 131251395642392173351566720,
   21605145237815689341954720, 2857937439816784855996800,
   308752708119021127412016, 27532727880800548855296,
   2039790840816219827904, 125938412857662485088,
   6479878715438454912, 276995787760291488,
   9773707959517536, 281648456044032,
   6522239596656, 118465714560,
   1625816832, 15854304,
   97920, 288]

theorem quadratic_pos (q : ℝ) (hq : 16 ≤ q) :
    0 < quadratic (coalescedFlag q) := by
  let s := q - 16
  have hs : 0 ≤ s := sub_nonneg.mpr hq
  have heq : q = 16 + s := by dsimp [s]; ring
  have hid : 576 * (quadratic (coalescedFlag q)) = horner s quadratic_pos_coeffs := by
    rw [quadratic_polynomial, heq]
    simp only [quadratic_pos_coeffs, horner]
    ring
  have hpos : 0 < horner s quadratic_pos_coeffs := by
    change 0 < (7201242665594443620113448960 : ℝ) + s * horner s _
    exact add_pos_of_pos_of_nonneg (by norm_num) (mul_nonneg hs (horner_nonneg s hs _))
  linarith

end BadalovFamily

#print axioms BadalovFamily.negative_defect
#print axioms BadalovFamily.scaled_bound
#print axioms BadalovFamily.quadratic_pos
