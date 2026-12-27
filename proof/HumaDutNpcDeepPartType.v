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
From Huma Require Import HumaDutNpcDeepPacket.
From Huma Require Import HumaDutNpcDeepPartHold.
Module NpcDeepPartType.
Import ReadZero ArbBus NpcDeepPartHold.
Definition checked p := wired p /\
 valid (incoming p) /\ valid (delayed p) /\
 width (incoming p)=257 /\ width (delayed p)=257 /\
 drives (packet p) 257 (VExprCond (op (push p)) (expr (incoming p)) (expr (delayed p))) /\
 field (incoming p) 0 26 = Some (Some (kind p)) /\
 valid (corrected p) /\ width (corrected p)=257 /\
 field (corrected p) 0 26 = Some (Some (t (packet p) 257 0)) /\
 from_output (id (load p)) (page (load p)) (idx (load p)) (corrected p) /\
 Capture.ff 5 (NpcDeepPacket.whole (kind_ff p) 5) (t (load p) 257 0) /\
 field (delayed p) 0 5 = Some (Some (NpcDeepPacket.whole (kind_ff p) 5)).
Lemma latched p st after : checked p -> PrfEdge.timing st after ->
 word after (id (kind_ff p)) =
 if flag st (id (push p)) then accepted st p else word st (id (kind_ff p)).
Proof.
  intros ((_&_&_&_&D&_)&A&B&W&Z0&M&T&C&X&Y&F&K&Z) (d&a&H&U&R&J&E).
  pose proof (evaluate d st _ H A) as V. rewrite W in V.
  pose proof (evaluate d st _ H B) as P. rewrite Z0 in P.
  pose proof (tap_bit _ _ H _ _ _ (width_of _ _ _ D)) as Q.
  pose proof (LoadLogic.mux _ _ H _ _ _ _ _ _ _ _ _ _ M ltac:(lia) Q V P) as T0.
  pose proof (WbBase.observed_pin d st _ 257 _ (proj2 T0)) as T1.
  assert (Y0:word st (id (packet p))=if flag st (id (push p)) then val st (incoming p) else val st (delayed p)).
  { unfold word at 1. rewrite T1. reflexivity. }
  pose proof (driven d st _ _ _ _ true H R C ltac:(lia) F) as X0.
  pose proof (Capture.capture _ _ _ J E _ _ _ K) as L.
  change (word after (id (kind_ff p)) = StqWrite.cut (word st (id (load p))) 0 5) in L.
  pose proof (slice d st _ 0 26 _ H C ltac:(lia) ltac:(lia) ltac:(lia) Y) as Q1.
  pose proof (slice d st _ 0 26 _ H A ltac:(lia) ltac:(lia) ltac:(lia) T) as Q2.
  change (StqWrite.cut (val st (corrected p)) 0 26 = StqWrite.cut (word st (id (packet p))) 0 26) in Q1.
  change (StqWrite.cut (val st (incoming p)) 0 26 = StqWrite.cut (word st (id (channel p))) 0 26) in Q2.
  rewrite L,X0,<- (NpcDeepRelay.sub _ 0 26 0 5 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)),Q1,Y0.
  destruct (flag st (id (push p))).
  - rewrite Q2. apply NpcDeepRelay.sub;lia.
  - rewrite (NpcDeepRelay.sub _ 0 26 0 5 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
    exact (slice d st _ 0 5 _ H B ltac:(lia) ltac:(lia) ltac:(lia) Z).
Qed.
Theorem held init env s j p : DutTrace.legal init env s (S j) -> checked p ->
 flag (fst(s(S j))) (id (slot p))=true -> NpcDeepGate.nonbranch (word (fst(s(S j))) (id (kind_ff p))).
Proof.
 induction j as [|j IH];intros L A F;destruct (previous _ _ _ _ _ L (proj1 A) F) as [R B].
 - destruct L as (q & ins & outs & rows & _ & _ & _ & _ & _ & Z & _).
   discriminate (Retire.unique _ _ _ _ _ R Z).
 - rewrite (latched _ _ _ A (PrfEdge.running _ _ _ _ L R)).
   pose proof (DutEdge.previous _ _ _ _ L) as P.
   destruct (Frame.at_edge _ _ _ _ P) as [d H].
   destruct (flag (fst(s(S j))) (id (push p))) eqn:X.
   + exact (pushed _ _ H _ (proj1 A) X).
   + exact (IH P A (back _ _ H _ (proj1 A) B X)).
Qed.
Theorem live init env s j p : DutTrace.legal init env s (S j) -> checked p ->
 flag (fst(s(S j))) (id (act p))=true -> NpcDeepGate.nonbranch (word (fst(s(S j))) (id (kind_ff p))).
Proof.
 intros L A F. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 exact (held _ _ _ _ _ L A (fired _ _ H p (proj1 A) F)).
Qed.
End NpcDeepPartType.
