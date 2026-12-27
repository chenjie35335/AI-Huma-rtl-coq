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
From Huma Require Import HumaDutLoadCore HumaDutInput HumaDutEdge HumaDutCapture
  HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2 HumaDutSlotsBank3
  HumaDutSlotsBank4 HumaDutCapture2 HumaStore.
Import Capture.
From Huma Require Import HumaDutStq HumaDutStqLanes HumaDutStqPack HumaDutStqArray.
Import Stq StqPack StqArray.
From Huma Require Import HumaDutStqRead HumaDutStqPorts0 HumaDutStqPorts1.
From Huma Require Import HumaDutStqTrace HumaDutStqUpdate HumaDutStqWrite LatestVisibleWrite.
Import StqUpdate StqWrite StqTrace.
From Huma Require Import HumaDutStqDataRows HumaDutStqDataStage HumaDutStqStaRows
  HumaDutStqStaStage HumaDutStqStaMux HumaDutStqStaFields HumaDutStqStaHistory
  HumaDutStqStaBare HumaDutStqStaDeferred HumaDutStqStaTrRows HumaDutStqStaTrMux.
Import StqDataRows StqStaRows StqStaStage StqStaReplay StqStaBare StqStaDeferred.
Module StqStaRequest.
Definition first := Pin 282270 501 760.
Definition valid := Pin 117768 501 151.
Record path := Path {
  tr:StqStaBare.route; low:bool; branch1:pin; branch2:pin; defer:pin; out1:pin; out2:pin }.
Definition a0 := Path t0 true (Pin 96022 502 861) (Pin 96024 503 766) (Pin 96026 508 466) (Pin 282267 503 771) (Pin 282264 504 516).
Definition a1 := Path t1 false (Pin 96028 502 862) (Pin 96031 503 767) (Pin 96033 508 467) (Pin 282256 503 774) (Pin 282253 504 519).
Definition a2 := Path t2 false (Pin 96035 502 863) (Pin 96037 503 768) (Pin 96040 508 468) (Pin 282245 503 777) (Pin 282242 504 522).
Definition tap_va p := operand_id (src (source p)).
Definition fallback (b:bool) := if b then ref first else RV.lit 32 0.
Definition cert a :=
  at_pin (branch1 a) 1 /\ at_pin (branch2 a) 1 /\ at_pin (defer a) 1 /\
  drives (out1 a) 32 (VExprCond (ref (branch1 a)) (ref (tap_va p1)) (fallback (low a))) /\
  drives (out2 a) 32 (VExprCond (ref (branch2 a)) (ref (tap_va p2)) (ref (out1 a))) /\
  drives (request (tr a)) 32 (VExprCond (ref (defer a)) (slice lower 166 119 32) (ref (out2 a))).
Lemma checked : at_pin valid 3 /\ at_pin lower 166 /\ at_pin (tap_va p0) 32 /\
  at_pin (tap_va p1) 32 /\ at_pin (tap_va p2) 32 /\
  drives first 32 (VExprCond (slice valid 3 0 1) (ref (tap_va p0)) (RV.lit 32 0)) /\
  cert a0 /\ cert a1 /\ cert a2.
Proof. vm_compute. repeat constructor. Qed.
Definition choose st a old x y z :=
  if flag_of st (defer a) then old
  else if flag_of st (branch2 a) then z
  else if flag_of st (branch1 a) then y
  else if low a && (grab st valid 0 1 =? 1) then x else 0.
Definition request_at env (snapshots:nat->IFF) j a :=
  let st:=fst (snapshots j) in
  choose st a (StqStaHistory.addr env snapshots j (StqStaDeferred.index st))
    (va env snapshots j p0) (va env snapshots j p1) (va env snapshots j p2).
Section Frame.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation G := (good d st).
Local Notation w := (fun p => word st (id (tap_va p))).
Lemma first_address b :
  G 32 (fallback b) (if b && (grab st valid 0 1 =? 1) then w p0 else 0).
Proof.
  destruct b;cbn [andb];[|split;[lia|reflexivity]].
  destruct checked as (A & _ & P & _ & _ & C & _).
  destruct (fragment _ _ H valid 3 0 1 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) A) as [U V].
  destruct (full _ _ H (tap_va p0) 32 ltac:(lia) P) as [T R].
  destruct (grab st valid 0 1 =? 1) eqn:E;[apply Z.eqb_eq in E|apply Z.eqb_neq in E];
    change (0<=grab st valid 0 1<2) in U.
  - rewrite E in V. split;[exact T|]. apply (compute _ _ H _ _ _ _ _ _ C).
    apply resize_same;[lia|exact T|]. unfold ev. cbn [evalExpr]. unfold ev in V,R. rewrite V,R. reflexivity.
  - assert (grab st valid 0 1 = 0) as J by lia. rewrite J in V.
    split;[lia|]. apply (compute _ _ H _ _ _ _ _ _ C).
    apply resize_same;[lia|lia|]. unfold ev. cbn [evalExpr]. unfold ev in V,R. rewrite V,R. reflexivity.
Qed.
Lemma physical a : cert a ->
  word st (id (request (tr a))) = choose st a (grab st lower 119 32) (w p0) (w p1) (w p2).
Proof.
  intros (A & B & C & X & Y & Z). destruct checked as (_ & L & _ & S & T & _).
  pose proof (LoadLogic.mux _ _ H _ _ _ _ _ _ _ _ _ _ X ltac:(lia)
    (StqWrite.flagbit _ _ H (branch1 a) A) (full _ _ H (tap_va p1) 32 ltac:(lia) S) (first_address (low a))) as U.
  pose proof (LoadLogic.mux _ _ H _ _ _ _ _ _ _ _ _ _ Y ltac:(lia)
    (StqWrite.flagbit _ _ H (branch2 a) B) (full _ _ H (tap_va p2) 32 ltac:(lia) T) U) as V.
  pose proof (LoadLogic.mux _ _ H _ _ _ _ _ _ _ _ _ _ Z ltac:(lia)
    (StqWrite.flagbit _ _ H (defer a) C) (fragment _ _ H lower 166 119 32 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) L) V) as W.
  exact (result _ _ H _ _ _ _ Z (proj2 W)).
Qed.
End Frame.
Theorem on_trace start env snapshots j a :
  DutTrace.legal start env snapshots j -> cert a ->
  word (fst (snapshots j)) (id (request (tr a))) = request_at env snapshots j a.
Proof.
  intros L C. destruct (Frame.at_edge _ _ _ _ L) as [d H].
  rewrite (physical _ _ H _ C). unfold request_at.
  pose proof (proj2 (proj2 (values _ _ _ _ 0 p0 L (or_introl eq_refl)))) as A.
  pose proof (proj2 (proj2 (values _ _ _ _ 0 p1 L (or_intror (or_introl eq_refl))))) as B.
  pose proof (proj2 (proj2 (values _ _ _ _ 0 p2 L (or_intror (or_intror (or_introl eq_refl)))))) as D.
  rewrite <- A,<- B,<- D,<- (StqStaDeferred.on_trace _ _ _ _ L). reflexivity.
Qed.
End StqStaRequest.
