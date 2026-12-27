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
From Huma Require Import HumaDutPtwNextThreshold HumaDutPtwNextAddress HumaDutMatchFtqLogic.
From Huma Require Import HumaDutPtwNextSelect.
From Huma Require Import HumaDutStqWrite.
From Huma Require Import HumaDutPtwNextPacked HumaDutPtwNextSelectCheck
  HumaDutWalkNextBarePhase HumaDutWalkNextBareIdle HumaDutPtwNextLookupRecords.
From Huma Require Import HumaDutPtwNextPpn HumaDutPtwNextResult HumaDutPtwNextPayload
  HumaDutPtwNextAligned HumaDutPtwNextObserved HumaDutPtwNextKeep HumaDutPtwNextValid
  HumaDutPtwNextPage HumaDutPtwNextDirect.
From Huma Require HumaWalkChecker.
From Huma Require Import HumaDutCsrIrq HumaDutPtwNextTranslated.
From Huma Require Import HumaDutPtwNextGate HumaDutPtwNextHit HumaDutPtwNextAccess HumaDutPtwNextPhysical.
From Huma Require HumaWalkChecker HumaPtw HumaPtwAccess.
From Huma Require Import HumaDutPtwNextRefFault.
From Huma Require Import HumaDutPtwNextHot HumaDutPtwNextCache HumaDutPtwNextLayout
  HumaDutPtwNextRows HumaDutPtwNextWays.
From Huma Require Import HumaDutPtwNextOneHot HumaDutPtwNextLineHistory HumaDutPtwNextRecent HumaDutPtwNextArray HumaDutPtwNextMask HumaDutPtwNextWrite HumaDutCapture HumaDutPtwNextCanonical.
Module PipelineItlbGate.
Import Bus.
Definition present st n:=Z.testbit (word st 262123) n.
Definition gates (i:nat):=match i with
 | 0%nat => (Tap 159381 1 None 129 912, Tap 330318 1 None 124 384)
 | 1%nat => (Tap 159388 1 None 129 913, Tap 330316 1 None 124 385)
 | 2%nat => (Tap 159395 1 None 129 914, Tap 330314 1 None 124 386)
 | 3%nat => (Tap 159402 1 None 129 915, Tap 330312 1 None 124 387)
 | 4%nat => (Tap 159409 1 None 129 916, Tap 330309 1 None 124 388)
 | 5%nat => (Tap 159416 1 None 129 917, Tap 330307 1 None 124 389)
 | 6%nat => (Tap 159424 1 None 129 918, Tap 330305 1 None 124 390)
 | 7%nat => (Tap 159431 1 None 129 919, Tap 330303 1 None 124 391)
 | 8%nat => (Tap 159438 1 None 129 920, Tap 330301 1 None 124 392)
 | 9%nat => (Tap 159445 1 None 129 921, Tap 330298 1 None 124 393)
 | 10%nat => (Tap 159452 1 None 129 922, Tap 330296 1 None 124 394)
 | 11%nat => (Tap 159460 1 None 129 923, Tap 330294 1 None 124 395)
 | 12%nat => (Tap 159467 1 None 129 924, Tap 330292 1 None 124 396)
 | 13%nat => (Tap 159475 1 None 129 925, Tap 330290 1 None 124 397)
 | 14%nat => (Tap 159483 1 None 129 926, Tap 330287 1 None 124 398)
 | 15%nat => (Tap 159491 1 None 129 927, Tap 330285 1 None 124 399)
 | 16%nat => (Tap 159500 1 None 129 928, Tap 330283 1 None 124 400)
 | 17%nat => (Tap 159508 1 None 129 929, Tap 330281 1 None 124 401)
 | 18%nat => (Tap 159516 1 None 129 930, Tap 330279 1 None 124 402)
 | 19%nat => (Tap 159524 1 None 129 931, Tap 330276 1 None 124 403)
 | 20%nat => (Tap 159532 1 None 129 932, Tap 330274 1 None 124 404)
 | 21%nat => (Tap 159540 1 None 129 933, Tap 330272 1 None 124 405)
 | 22%nat => (Tap 159548 1 None 129 934, Tap 330270 1 None 124 406)
 | 23%nat => (Tap 159556 1 None 129 935, Tap 330268 1 None 124 407)
 | 24%nat => (Tap 159564 1 None 129 936, Tap 330265 1 None 124 408)
 | 25%nat => (Tap 159572 1 None 129 937, Tap 330263 1 None 124 409)
 | 26%nat => (Tap 159580 1 None 129 938, Tap 330261 1 None 124 410)
 | 27%nat => (Tap 159587 1 None 129 939, Tap 330259 1 None 124 411)
 | 28%nat => (Tap 159594 1 None 129 940, Tap 330257 1 None 124 412)
 | 29%nat => (Tap 159601 1 None 129 941, Tap 330254 1 None 124 413)
 | 30%nat => (Tap 159608 1 None 129 942, Tap 330252 1 None 124 414)
 | 31%nat => (Tap 159616 1 None 129 943, Tap 330250 1 None 124 415)
 | 32%nat => (Tap 159623 1 None 129 944, Tap 330248 1 None 124 416)
 | 33%nat => (Tap 159630 1 None 129 945, Tap 330246 1 None 124 417)
 | 34%nat => (Tap 159638 1 None 129 946, Tap 330243 1 None 124 418)
 | 35%nat => (Tap 159646 1 None 129 947, Tap 330241 1 None 124 419)
 | 36%nat => (Tap 159654 1 None 129 948, Tap 330239 1 None 124 420)
 | 37%nat => (Tap 159661 1 None 129 949, Tap 330237 1 None 124 421)
 | 38%nat => (Tap 159668 1 None 129 950, Tap 330235 1 None 124 422)
 | 39%nat => (Tap 159675 1 None 129 951, Tap 330232 1 None 124 423)
 | 40%nat => (Tap 159682 1 None 129 952, Tap 330230 1 None 124 424)
 | 41%nat => (Tap 159689 1 None 129 953, Tap 330228 1 None 124 425)
 | 42%nat => (Tap 159696 1 None 129 954, Tap 330226 1 None 124 426)
 | 43%nat => (Tap 159703 1 None 129 955, Tap 330224 1 None 124 427)
 | 44%nat => (Tap 159710 1 None 129 956, Tap 330221 1 None 124 428)
 | 45%nat => (Tap 159717 1 None 129 957, Tap 330219 1 None 124 429)
 | 46%nat => (Tap 159724 1 None 129 958, Tap 330217 1 None 124 430)
 | 47%nat => (Tap 159731 1 None 129 959, Tap 330215 1 None 124 431)
 | 48%nat => (Tap 159738 1 None 129 960, Tap 330213 1 None 124 432)
 | 49%nat => (Tap 159745 1 None 129 961, Tap 330210 1 None 124 433)
 | 50%nat => (Tap 159753 1 None 129 962, Tap 330208 1 None 124 434)
 | 51%nat => (Tap 159760 1 None 129 963, Tap 330206 1 None 124 435)
 | 52%nat => (Tap 159768 1 None 129 964, Tap 330204 1 None 124 436)
 | 53%nat => (Tap 159776 1 None 129 965, Tap 330202 1 None 124 437)
 | 54%nat => (Tap 159784 1 None 129 966, Tap 330199 1 None 124 438)
 | 55%nat => (Tap 159792 1 None 129 967, Tap 330197 1 None 124 439)
 | 56%nat => (Tap 159800 1 None 129 968, Tap 330195 1 None 124 440)
 | 57%nat => (Tap 159808 1 None 129 969, Tap 330193 1 None 124 441)
 | 58%nat => (Tap 159816 1 None 129 970, Tap 330191 1 None 124 442)
 | 59%nat => (Tap 159824 1 None 129 971, Tap 330188 1 None 124 443)
 | 60%nat => (Tap 159832 1 None 129 972, Tap 330186 1 None 124 444)
 | 61%nat => (Tap 159840 1 None 129 973, Tap 330184 1 None 124 445)
 | 62%nat => (Tap 159848 1 None 129 974, Tap 330182 1 None 124 446)
 | 63%nat => (Tap 159856 1 None 129 975, Tap 330180 1 None 124 447)
 | _=>(Tap 0 1 None 0 0,Tap 0 1 None 0 0) end.
Definition valid_pin i:=Tap 262123 64 (Some (Z.of_nat i)) 867 313.
Lemma gate i:(i<64)%nat -> let x:=fst (gates i) in let y:=snd (gates i) in
 ArbBus.field PtwHot.hits (Z.of_nat i) 1=Some (Some x) /\
 row_at cells (page x) (index x)=Some (assignment (key x) 1
  (VExprBinOp VBinLAnd (tap_expr 1 (valid_pin i)) (node (key y)))) /\
 proper 1 (valid_pin i) /\ located (page y) (index y) (key y) 1 /\ offset x=None.
Proof. intro I. do 64 (destruct i;[vm_compute;repeat constructor;discriminate|]);lia. Qed.

End PipelineItlbGate.
