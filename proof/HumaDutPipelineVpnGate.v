From Coq Require Import btauto.Btauto.
From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect.
Import Frame NativeStore Pack Select.
From Huma Require Import HumaDutBus HumaDutSlots.
Import Bus.
From Huma Require Import HumaDutLoadCore HumaDutInput HumaDutStq HumaDutRobFlags
  HumaDutReclaim HumaDutReadRoute.
From Huma Require Import HumaDutPtwNext HumaDutEdge HumaDutEdgeRetire HumaDutReadZero
  HumaDutPc HumaDutRetire.
From Huma Require HumaWalkChecker.
Import ReadZero LoadLogic PtwNext.
From Huma Require Import HumaDutReadRoute HumaDutArbBus HumaDutReadTree.
From Huma Require Import HumaDutCapture HumaDutMatchFtqLogic.
From Huma Require Import HumaDutPtwNextLine.
From Huma Require Import HumaDutPtwNextLineCheck.
From Huma Require Import HumaDutPtwNextLineCheck0 HumaDutPtwNextLineCheck1 HumaDutPtwNextLineCheck2
  HumaDutPtwNextLineCheck3 HumaDutPtwNextLineRead HumaDutPtwNextOneHot HumaDutPtwNextLayout
  HumaDutPtwNextRows HumaDutPtwNextCache HumaDutPtwNextThreshold HumaDutPtwNextTranslated HumaDutCsrIrq.
From Huma Require Import HumaDutPtwNextLineHit HumaDutPtwNextLineArray HumaDutStqWrite
  HumaDutWalkNextBarePhase HumaDutPtwNextLineMask.
From Huma Require Import HumaDutEdge.
From Huma Require Import HumaDutPtwNextLineLayout HumaDutPtwNextLineSource HumaDutPtwNextLineRefill
  HumaDutPtwNextWrite HumaDutPtwNextArray HumaDutPtwNextMask HumaDutPtwNextRecent HumaDutPtwNextPpn
  HumaDutMatchDiagTrace HumaDutMatchFtqEdge HumaDutPrfEdge HumaDutStq HumaDutPtwNextRefill.
From Huma Require Import HumaDutWalkNextBareTrace HumaDutPtwNextLineWrite HumaDutPtwNextOneHot HumaDutPtwNextPayload
  HumaDutPtwNextCanonical HumaDutPtwNextIwalk HumaDutInput HumaDutRetire.
From Huma Require Import HumaDutPtwNextLineHistory HumaDutPipelineVpnLayout HumaDutPipelineItlbGate HumaDutPtwNextHot.
Module PipelineVpnGate.
Import PipelineItlbGate PipelineVpnLayout Bus.
Definition pins (n:nat):=match n with
 | 0%nat => (Tap 159380 1 None 115 270,Tap 330319 1 None 122 283)
 | 1%nat => (Tap 159387 1 None 115 272,Tap 330317 1 None 122 284)
 | 2%nat => (Tap 159394 1 None 115 274,Tap 330315 1 None 122 285)
 | 3%nat => (Tap 159401 1 None 115 276,Tap 330313 1 None 122 286)
 | 4%nat => (Tap 159408 1 None 115 278,Tap 330310 1 None 122 287)
 | 5%nat => (Tap 159415 1 None 115 280,Tap 330308 1 None 122 288)
 | 6%nat => (Tap 159423 1 None 115 282,Tap 330306 1 None 122 289)
 | 7%nat => (Tap 159430 1 None 115 284,Tap 330304 1 None 122 290)
 | 8%nat => (Tap 159437 1 None 115 286,Tap 330302 1 None 122 291)
 | 9%nat => (Tap 159444 1 None 115 288,Tap 330299 1 None 122 292)
 | 10%nat => (Tap 159451 1 None 115 290,Tap 330297 1 None 122 293)
 | 11%nat => (Tap 159459 1 None 115 292,Tap 330295 1 None 122 294)
 | 12%nat => (Tap 159466 1 None 115 294,Tap 330293 1 None 122 295)
 | 13%nat => (Tap 159474 1 None 115 296,Tap 330291 1 None 122 296)
 | 14%nat => (Tap 159482 1 None 115 298,Tap 330288 1 None 122 297)
 | 15%nat => (Tap 159490 1 None 115 300,Tap 330286 1 None 122 298)
 | 16%nat => (Tap 159499 1 None 115 302,Tap 330284 1 None 122 299)
 | 17%nat => (Tap 159507 1 None 115 304,Tap 330282 1 None 122 300)
 | 18%nat => (Tap 159515 1 None 115 306,Tap 330280 1 None 122 301)
 | 19%nat => (Tap 159523 1 None 115 308,Tap 330277 1 None 122 302)
 | 20%nat => (Tap 159531 1 None 115 310,Tap 330275 1 None 122 303)
 | 21%nat => (Tap 159539 1 None 115 312,Tap 330273 1 None 122 304)
 | 22%nat => (Tap 159547 1 None 115 314,Tap 330271 1 None 122 305)
 | 23%nat => (Tap 159555 1 None 115 316,Tap 330269 1 None 122 306)
 | 24%nat => (Tap 159563 1 None 115 318,Tap 330266 1 None 122 307)
 | 25%nat => (Tap 159571 1 None 115 320,Tap 330264 1 None 122 308)
 | 26%nat => (Tap 159579 1 None 115 322,Tap 330262 1 None 122 309)
 | 27%nat => (Tap 159586 1 None 115 324,Tap 330260 1 None 122 310)
 | 28%nat => (Tap 159593 1 None 115 326,Tap 330258 1 None 122 311)
 | 29%nat => (Tap 159600 1 None 115 328,Tap 330255 1 None 122 312)
 | 30%nat => (Tap 159607 1 None 115 330,Tap 330253 1 None 122 313)
 | 31%nat => (Tap 159615 1 None 115 332,Tap 330251 1 None 122 314)
 | 32%nat => (Tap 159622 1 None 115 334,Tap 330249 1 None 122 315)
 | 33%nat => (Tap 159629 1 None 115 336,Tap 330247 1 None 122 316)
 | 34%nat => (Tap 159637 1 None 115 338,Tap 330244 1 None 122 317)
 | 35%nat => (Tap 159645 1 None 115 340,Tap 330242 1 None 122 318)
 | 36%nat => (Tap 159653 1 None 115 342,Tap 330240 1 None 122 319)
 | 37%nat => (Tap 159660 1 None 115 344,Tap 330238 1 None 122 320)
 | 38%nat => (Tap 159667 1 None 115 346,Tap 330236 1 None 122 321)
 | 39%nat => (Tap 159674 1 None 115 348,Tap 330233 1 None 122 322)
 | 40%nat => (Tap 159681 1 None 115 350,Tap 330231 1 None 122 323)
 | 41%nat => (Tap 159688 1 None 115 352,Tap 330229 1 None 122 324)
 | 42%nat => (Tap 159695 1 None 115 354,Tap 330227 1 None 122 325)
 | 43%nat => (Tap 159702 1 None 115 356,Tap 330225 1 None 122 326)
 | 44%nat => (Tap 159709 1 None 115 358,Tap 330222 1 None 122 327)
 | 45%nat => (Tap 159716 1 None 115 360,Tap 330220 1 None 122 328)
 | 46%nat => (Tap 159723 1 None 115 362,Tap 330218 1 None 122 329)
 | 47%nat => (Tap 159730 1 None 115 364,Tap 330216 1 None 122 330)
 | 48%nat => (Tap 159737 1 None 115 366,Tap 330214 1 None 122 331)
 | 49%nat => (Tap 159744 1 None 115 368,Tap 330211 1 None 122 332)
 | 50%nat => (Tap 159752 1 None 115 370,Tap 330209 1 None 122 333)
 | 51%nat => (Tap 159759 1 None 115 372,Tap 330207 1 None 122 334)
 | 52%nat => (Tap 159767 1 None 115 374,Tap 330205 1 None 122 335)
 | 53%nat => (Tap 159775 1 None 115 376,Tap 330203 1 None 122 336)
 | 54%nat => (Tap 159783 1 None 115 378,Tap 330200 1 None 122 337)
 | 55%nat => (Tap 159791 1 None 115 380,Tap 330198 1 None 122 338)
 | 56%nat => (Tap 159799 1 None 115 382,Tap 330196 1 None 122 339)
 | 57%nat => (Tap 159807 1 None 115 384,Tap 330194 1 None 122 340)
 | 58%nat => (Tap 159815 1 None 115 386,Tap 330192 1 None 122 341)
 | 59%nat => (Tap 159823 1 None 115 388,Tap 330189 1 None 122 342)
 | 60%nat => (Tap 159831 1 None 115 390,Tap 330187 1 None 122 343)
 | 61%nat => (Tap 159839 1 None 115 392,Tap 330185 1 None 122 344)
 | 62%nat => (Tap 159847 1 None 115 394,Tap 330183 1 None 122 345)
 | 63%nat => (Tap 159855 1 None 115 396,Tap 330181 1 None 122 346)
 | _ => (Tap 0 1 None 0 0, Tap 0 1 None 0 0) end.
Definition high (t:tap):=Tap (key t) 20 (Some 10) (page t) (index t).
Definition req:=Tap 158937 20 None 110 171.
Definition check (y a b v:tap):=
 row_at cells (page y) (index y)=Some (assignment (key y) 1 (VExprCond (node (key a)) (RV.lit 1 0) (node (key b)))) /\
 row_at cells (page a) (index a)=Some (assignment (key a) 1 (VExprBinOp VBinNEq (tap_expr 10 (high v)) (tap_expr 10 (high req)))) /\
 located (page b) (index b) (key b) 1 /\ proper 10 (high v) /\ offset v=None.
Lemma pin n:(n<64)%nat -> check (snd (gates n)) (fst (pins n)) (snd (pins n)) (tag n).
Proof. do 64 (destruct n;[intro;vm_compute;repeat constructor;discriminate|]);lia. Qed.
Lemma direct:check (Tap 330098 1 None 124 448) (Tap 160005 1 None 115 400)
 (Tap 330099 1 None 122 348) (Tap 262132 20 None 867 322).
Proof. vm_compute;repeat constructor;discriminate. Qed.
End PipelineVpnGate.

