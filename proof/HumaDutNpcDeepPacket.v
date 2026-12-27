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
From Huma Require Import HumaDutLoadCore HumaDutLoadDecode.
From Huma Require Import HumaDutLoadAddress.
Import LoadLogic.
From Huma Require Import HumaDutResult HumaDutDest HumaDutCsrIrq HumaDutReadRoute.
Import Result.
From Huma Require Import HumaDutReclaim HumaDutEdgeRetire.
From Huma Require Import HumaDutRobFlags HumaDutPriority HumaDutIrqWindow HumaDutEdge
 HumaDutRobDoneBase.
Import Done.
From Huma Require Import HumaDutRobDoneWinner HumaDutRobDoneGrant HumaDutRobDoneHead
 HumaDutRobDoneCursor HumaDutRobDoneCapacity HumaDutInput HumaDutRetire HumaDutWbBase.
From Huma Require Import HumaDutRobDoneExecute HumaDutRobDoneIssueData HumaDutNpcNextPacket HumaDutRobDoneIssue
 HumaDutNpcNextHistory HumaDutNpcNextOrigin HumaDutNpcNextPort HumaDutNpcNextLife
 HumaDutNpcNextProducer HumaDutWbRobRetained HumaDutStqWrite HumaDutArbBus HumaDutCapture HumaDutMatchExtract.
From Huma Require Import HumaDutNpcDeepLaunch HumaDutNpcNextBru HumaDutNpcNextCond.
From Huma Require Import HumaDutReadZero HumaDutExAluWinner HumaDutPrfEdge HumaDutPc.
From Huma Require Import HumaDutNpcDeepGate HumaDutNpcDeepRelay HumaDutExMulMask.
Module NpcDeepPacket.
Import ReadZero NpcDeepGate ArbBus.
Record route := Route { flow:path; packet:link; winner:link; kind_ff:link; load:link;
 incoming:bus; delayed:bus; corrected:bus; payload:bus; zero:link; two:link; diag_en:link }.
Definition whole x w := Tap (id x) w None (page x) (idx x).
Definition uop p := t (winner p) 193 108.
Definition checked_path p :=
  wired (flow p) /\
  valid (incoming p) /\ valid (delayed p) /\
  width (incoming p)=257 /\ width (delayed p)=257 /\
  drives (packet p) 257 (VExprCond (op (push (flow p))) (expr (incoming p)) (expr (delayed p))) /\
  field (incoming p) 0 26 = Some (Some (kind (flow p))) /\
  valid (corrected p) /\ width (corrected p)=257 /\
  field (corrected p) 0 26 = Some (Some (t (packet p) 257 0)) /\
  from_output (id (load p)) (page (load p)) (idx (load p)) (corrected p) /\
  Capture.ff 5 (whole (kind_ff p) 5) (t (load p) 257 0) /\
  valid (payload p) /\ width (payload p)=193 /\
  drives (winner p) 193 (VExprBinOp VBinBAnd (expr (payload p)) (ExMulMask.mask193 (op (mask (flow p))))) /\
  field (payload p) 108 5 = Some (Some (whole (kind_ff p) 5)) /\
  proper 5 (uop p) /\
  drives (zero p) 1 (VExprUniOp VUniNot (tap_expr 5 (uop p))) /\
  drives (two p) 1 (VExprBinOp VBinEq (tap_expr 5 (uop p)) (RV.lit 5 2)) /\
  drives (diag_en p) 1 (VExprBinOp VBinBOr (op (zero p)) (op (two p))).
Lemma latched p st after : checked_path p -> PrfEdge.timing st after ->
  flag st (id (push (flow p)))=true ->
  word after (id (kind_ff p))=accepted st (flow p).
Proof.
  intros ((_&_&_&_&D&_)&A&B&W&Z0&M&T&C&X&Y&F&K&_) (d&a&H&U&R&J&E) I.
  pose proof (evaluate d st _ H A) as V. rewrite W in V.
  pose proof (evaluate d st _ H B) as P. rewrite Z0 in P.
  pose proof (tap_bit _ _ H _ _ _ (width_of _ _ _ D)) as Q. rewrite I in Q.
  pose proof (LoadLogic.mux _ _ H _ _ _ _ _ _ _ _ _ _ M ltac:(lia) Q V P) as T0.
  pose proof (WbBase.observed_pin d st _ 257 _ (proj2 T0)) as T1.
  assert (Y0:word st (id (packet p))=val st (incoming p)).
  { unfold word. rewrite T1. reflexivity. }
  pose proof (driven d st _ _ _ _ true H R C ltac:(lia) F) as X0.
  pose proof (Capture.capture _ _ _ J E _ _ _ K) as L.
  change (word after (id (kind_ff p)) = StqWrite.cut (word st (id (load p))) 0 5) in L.
  pose proof (slice d st _ 0 26 _ H C ltac:(lia) ltac:(lia) ltac:(lia) Y) as Q1.
  pose proof (slice d st _ 0 26 _ H A ltac:(lia) ltac:(lia) ltac:(lia) T) as Q2.
  change (StqWrite.cut (val st (corrected p)) 0 26 = StqWrite.cut (word st (id (packet p))) 0 26) in Q1.
  change (StqWrite.cut (val st (incoming p)) 0 26 = StqWrite.cut (word st (id (channel (flow p)))) 0 26) in Q2.
  rewrite L,X0,<- (NpcDeepRelay.sub _ 0 26 0 5 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)),Q1,Y0,Q2.
  apply NpcDeepRelay.sub;lia.
Qed.
Lemma selected p d st : checked_path p -> observed d st ->
  flag st (id (active (flow p)))=true -> pick st 5 (uop p) = word st (id (kind_ff p)).
Proof.
  intros ((_&_&_&_&_&G&_)&_&_&_&_&_&_&_&_&_&_&_&A&W&D&T&_) H I.
  pose proof (ExAluWinner.permit _ _ H _ _ _ _ G I) as Q.
  pose proof (NpcNextPacket.masked _ _ H _ _ _ _ _ W A D Q) as X.
  change (StqWrite.cut (word st (id (winner p))) 108 5 = word st (id (kind_ff p))). rewrite X.
  exact (slice d st _ 108 5 _ H A ltac:(lia) ltac:(lia) ltac:(lia) T).
Qed.
Lemma quiet p d st : checked_path p -> observed d st ->
  nonbranch (pick st 5 (uop p)) -> flag st (id (diag_en p))=false.
Proof.
  intros (_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&T&K&G&P) H [N M].
  destruct (good_tap d st H 5 _ ltac:(lia) T) as [X Y].
  set (x:=pick st 5 (uop p)) in *.
  assert (A:PhysicalGuard.read d st (id (zero p)) false).
  { apply (Frame.compute _ _ H _ _ _ _ _ _ K).
    unfold ev,RV.resize,RV.cast. cbn [evalExpr sfbits]. unfold ev in Y. rewrite Y.
    change (value 1 (Z.land ((Z.b2z ((x mod 2^5) =? 0) mod 2) mod 2) 1) = value 1 0).
    rewrite (Z.mod_small _ _ X), (proj2 (Z.eqb_neq _ _) N). reflexivity. }
  assert (B:PhysicalGuard.read d st (id (two p)) false).
  { apply (Frame.compute _ _ H _ _ _ _ _ _ G).
    unfold ev,RV.resize,RV.cast. cbn [evalExpr sfbits]. unfold ev in Y. rewrite Y.
    change (value 1 (Z.land ((Z.b2z ((x mod 2^5) =? 2) mod 2) mod 2) 1) = value 1 0).
    rewrite (Z.mod_small _ _ X), (proj2 (Z.eqb_neq _ _) M). reflexivity. }
  exact (ReadRoute.bit_value _ _ _ _ (gate_or _ _ H _ _ _ _ _ _ _ P A B)).
Qed.
Theorem excluded start env snapshots j p :
  DutTrace.legal start env snapshots (S j) -> checked_path p ->
  let st:=fst (snapshots (S j)) in
  flag st (id (completed (flow p)))=true -> flag st (id (diag_en p))=false.
Proof.
  intros L T st X. destruct (previous _ _ _ _ _ L (proj1 T) X) as [A [R [I N]]].
  destruct (Frame.at_edge _ _ _ _ L) as [d H].
  apply (quiet _ _ _ T H). rewrite (selected _ _ _ T H A),(latched _ _ _ T R I). exact N.
Qed.
End NpcDeepPacket.
