From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus
  HumaDutInput HumaDutSlots HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2
  HumaDutSlotsBank3 HumaDutSlotsBank4 HumaDutRetire HumaDutWbBase.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge HumaDutReadZero HumaDutPrfBank HumaDutPrfPort HumaDutDest.
From Huma Require Import HumaDutPrf HumaDutReadBank HumaDutEdgeRetire HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutPrfEdge HumaDutPrfUpdate HumaDutPrfHistory HumaDutPrfWriter HumaDutReadRoute.
Import PrfEdge.
From Huma Require Import HumaDutArb.
Import Arb.
From Huma Require Import HumaDutArbSources HumaDutArbLatch HumaDutArbKill HumaDutArbVectors HumaDutArbBus.
Import ArbSources.
From Huma Require Import HumaDutArbIssue HumaDutArbProducer HumaDutUValue.
From Huma Require Import HumaDutArbExec HumaDutArbInteger.
From Huma Require Import HumaDutCapture HumaDutStatusBits HumaDutExMulCapture.
Module ExMulEnable.
Import StatusBits ExMulCapture.
Record port := Port {
  uop:link; issue:link; type_ok:link; fire:link; held:link; nxt:link; enable:link; valid:link;
  overlap:link; kill:link; live:link; notkill:link; en:link }.
Definition p0 := Port (L 16304 395 28) (L 52775 507 242) (L 52740 402 350) (L 52741 509 439)
  (L 52743 378 21) (L 52744 511 479) (L 329610 513 550) (L 236267 849 295)
  (L 52733 100 104) (L 52734 105 894) (L 52735 295 36) (L 52737 110 374) (L 52738 296 92).
Definition p2 := Port (L 16623 439 474) (L 52847 507 313) (L 52827 442 289) (L 52828 509 1070)
  (L 52830 378 26) (L 52831 511 553) (L 329580 513 622) (L 236789 849 817)
  (L 52820 100 109) (L 52821 105 899) (L 52822 295 41) (L 52824 110 379) (L 52825 296 97).
Definition typ p := ReadZero.t (uop p) 165 0.
Definition check p := VExprBinOp VBinShr (RV.lit 32 16384)
  (VExprBinOp VBinMul (tap_expr 5 (typ p)) (RV.lit 32 1)).
Definition wired p :=
  proper 5 (typ p) /\ atwidth (issue p) 1 /\ atwidth (held p) 1 /\
  atwidth (valid p) 1 /\ atwidth (overlap p) 1 /\ atwidth (enable p) 1 /\
  drives (type_ok p) 1 (check p) /\
  drives (fire p) 1 (la (op (issue p)) (op (type_ok p))) /\
  drives (nxt p) 1 (VExprBinOp VBinLOr (op (held p)) (op (fire p))) /\
  drives (enable p) 1 (keep 1 (op (nxt p))) /\
  Capture.ff 1 (direct (valid p) 1) (direct (enable p) 1) /\
  drives (kill p) 1 (la (node 236994) (op (overlap p))) /\
  drives (live p) 1 (la (op (valid p)) (node 53168)) /\
  drives (notkill p) 1 (VExprUniOp VUniNot (op (kill p))) /\
  drives (en p) 1 (la (op (live p)) (op (notkill p))).
Definition issued st p := flag st (id (issue p)) = true /\ field (word st (id (uop p))) 0 5 = 14.
Lemma pushed st after p : PrfEdge.timing st after -> wired p -> issued st p ->
  flag st (id (fire p)) = true /\ word after (id (valid p)) = 1.
Proof.
  intros (d & a & H & _ & R & J & U) (T & I & W & _ & _ & M & A & B & C & D & F & _) [O Y].
  pose proof (proj2 (good_tap _ _ H 5 _ ltac:(lia) T)) as V.
  change (pick st 5 (typ p)) with (field (word st (id (uop p))) 0 5) in V. rewrite Y in V.
  assert (X:PhysicalGuard.read d st (id (type_ok p)) true).
  { apply (Frame.compute _ _ H _ _ _ _ _ _ A).
    unfold ev,check,RV.resize,RV.cast. cbn [evalExpr]. fold (ev d st). rewrite V. reflexivity. }
  pose proof (tap_bit _ _ H _ _ _ I) as Q. rewrite O in Q.
  pose proof (logical _ _ H _ _ _ true true B Q X) as E.
  split;[exact (ReadRoute.bit_value _ _ _ true E)|].
  pose proof (tap_bit _ _ H _ _ _ W) as P.
  assert (L:PhysicalGuard.read d st (id (nxt p)) true).
  { apply (Frame.compute _ _ H _ _ _ _ _ _ C).
    unfold ev,op,node,RV.resize,RV.cast. cbn [evalExpr]. unfold PhysicalGuard.read in P. unfold rd in E.
    rewrite P,E. destruct (flag st (id (held p)));reflexivity. }
  pose proof (masked_value _ _ H _ 1 _ true 1 D ltac:(lia) ltac:(lia) R L) as Z.
  rewrite (proj1 (typed _ _ H _ _ _ _ M)) in Z.
  pose proof (Capture.capture _ _ _ J U _ _ _ F) as K.
  change (word after (id (valid p)) = word st (id (enable p))) in K.
  rewrite K. unfold word. rewrite Z. reflexivity.
Qed.
Lemma enabled d st p : observed d st -> wired p -> word st (id (valid p)) = 1 ->
  flag st 89879 = false -> flag st 236994 = false -> flag st (id (en p)) = true.
Proof.
  intros H (_ & _ & _ & V & O & _ & _ & _ & _ & _ & _ & K & L & G & A) M X Y.
  pose proof (tap_bit _ _ H 89879 287 110 ltac:(vm_compute;auto)) as B. rewrite X in B.
  pose proof (tap_bit _ _ H 236994 849 1022 ltac:(vm_compute;auto)) as C. rewrite Y in C.
  pose proof (logical _ _ H _ _ _ false _ K C (tap_bit _ _ H _ _ _ O)) as T.
  assert (J:PhysicalGuard.read d st 53168 true).
  { apply (Frame.compute _ _ H 53168 1 288 67 (VExprUniOp VUniNot (node 89879)) 1 ltac:(vm_compute;reflexivity)).
    unfold ev,node,RV.resize,RV.cast. cbn [evalExpr]. unfold PhysicalGuard.read in B. rewrite B. reflexivity. }
  assert (F:PhysicalGuard.read d st (id (notkill p)) true).
  { apply (Frame.compute _ _ H _ _ _ _ _ _ G).
    unfold ev,op,node,RV.resize,RV.cast. cbn [evalExpr]. unfold rd in T. rewrite T. reflexivity. }
  pose proof (proj2 (PhysicalPc.get _ _ H _ _ _ _ V)) as W. rewrite M in W.
  pose proof (logical _ _ H _ _ _ true true L W J) as E.
  exact (ReadRoute.bit_value _ _ _ true (logical _ _ H _ _ _ true true A E F)).
Qed.
Lemma wired0 : wired p0. Proof. vm_compute;repeat constructor;discriminate. Qed.
Lemma wired2 : wired p2. Proof. vm_compute;repeat constructor;discriminate. Qed.
End ExMulEnable.
