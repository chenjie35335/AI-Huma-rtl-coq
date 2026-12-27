From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutBus.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge HumaDutReadZero.
From Huma Require Import HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutReadRoute.

From Huma Require Import HumaDutExMulCapture HumaDutCapture HumaDutExLoadResponse
 HumaDutMatchDecodeBus.

Import ExMulCapture.
From Huma Require Import HumaDutPipelineRetryPins.

Import PipelineRetryPins.
From Huma Require Import HumaDutWbRobRetained.
Import WbRobRetained.
From Huma Require Import HumaDutPipelineRetryCause.

From Huma Require Import HumaDutPipelineFillPins.
Import PipelineFillPins.
From Huma Require Import HumaDutPipelineFillView.
Import PipelineFillView.
From Huma Require Import HumaDutPipelineFillQueue.
Import PipelineFillQueue.

From Huma Require Import HumaDutPipelineFillRun.
From Huma Require Import HumaDutPipelineFillDelay.
Module PipelineFillSend.
Definition sent st:=flag st 271541.
Definition ack st:=flag st 268500.
Definition request st:=flag st 192952.
Definition old:=p 271541 874 289.
Definition accepted:=p 268500 871 1237.
Definition pushed:=p 191933 16 152.
Definition next:=p 191935 67 100.
Definition latch:=p 281112 102 486.
Definition launch:=p 192952 287 211.
Definition busy:=p 192951 286 268.
Definition eligible:=p 192950 102 485.
Lemma pins:
 atwidth old 1 /\ atwidth accepted 1 /\
 drives pushed 1 (VExprCond (op accepted) (RV.lit 1 1) (op old)) /\
 drives next 1 (VExprCond (op resp) (RV.lit 1 0) (op pushed)) /\
 drives latch 1 (VExprCond (node 2) (op next) (RV.lit 1 0)) /\ Capture.ff 1 (direct old 1) (direct latch 1) /\
 drives eligible 1 (inv next) /\ drives busy 1 (VExprUniOp VUniOr (op PipelineFillQueue.size)) /\
 drives launch 1 (la (op eligible) (op busy)).
Proof. vm_compute;repeat constructor;discriminate. Qed.
Theorem step init env s j:DutTrace.legal init env s (S j) ->
 MatchDecodeBus.powered (env j)=true ->
 let st:=fst(s j) in let aft:=fst(s(S j)) in
 sent aft=(negb (response st) && (ack st || sent st)) /\
 request st=(negb (sent aft) && negb (cnt aft=?0)).
Proof.
 intro L. intros P. cbv zeta.
 destruct pins as (O&A&B&C&D&E&I&K&T).
 destruct PipelineFillQueue.layout as (_&R&_&_&_&_&_&_&_&U&Z0&F).
 destruct (DutEdge.at_edge _ _ _ _ L) as [e [V W]].
 pose proof (Capture.capture _ _ _ V W _ _ _ E) as X.
 pose proof (Capture.capture _ _ _ V W _ _ _ F) as Y.
 change (word (fst(s(S j))) 271541=word (fst(s j)) (id latch)) in X.
 change (cnt (fst(s(S j)))=word (fst(s j)) (id PipelineFillQueue.qff)) in Y.
 destruct (MatchDecodeBus.reset _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d [H J]].
 rewrite (MatchDecodeBus.mask _ _ _ _ _ _ _ _ _ H J D ltac:(lia) (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ C))),P in X.
 rewrite (MatchDecodeBus.mask _ _ _ _ _ _ _ _ _ H J Z0 ltac:(lia) (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ U))),P in Y.
 assert (M:sent (fst(s(S j)))=flag (fst(s j)) (id next)) by (unfold sent,flag;now rewrite X).
 split.
 - rewrite M. unfold flag at 1.
   rewrite (ExLoadResponse.conditional _ _ H _ 1 _ _ _ _ 0 _ ltac:(lia) C (tap_bit _ _ H _ _ _ R)
    ltac:(split;[lia|reflexivity]) (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ B))),
    (ExLoadResponse.conditional _ _ H _ 1 _ _ _ _ 1 _ ltac:(lia) B (tap_bit _ _ H _ _ _ A)
    ltac:(split;[lia|reflexivity]) (PhysicalPc.get _ _ H _ _ _ _ O)).
   change (response (fst(s j))) with (flag (fst(s j)) (id resp)).
   change (ack (fst(s j))) with (flag (fst(s j)) (id accepted)).
   destruct (flag (fst(s j)) (id resp)),(flag (fst(s j)) (id accepted));reflexivity.
 - assert (N:PhysicalGuard.read d (fst(s j)) (id busy) (negb (cnt (fst(s(S j)))=?0))).
   { apply (Frame.compute _ _ H _ _ _ _ _ _ K).
     destruct (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ U)) as [Q G].
     unfold ev,RV.resize,RV.cast,op,node. cbn [evalExpr sfbits]. unfold rd in G. rewrite G.
     rewrite <-Y. rewrite <-Y in Q.
     change (ev d (fst(s j)) (RV.resize 1 (RV.lit 1 (Z.b2z (negb (cnt (fst(s(S j))) mod 2^4=?0)))))=
      value 1 (Z.b2z (negb (cnt (fst(s(S j)))=?0)))).
     rewrite (Z.mod_small _ _ Q). destruct (cnt (fst(s(S j)))=?0);reflexivity. }
   rewrite M. exact (ReadRoute.bit_value _ _ _ _ (logical _ _ H _ _ _ _ _ T
     (PipelineRetryCause.invert _ _ H _ _ _ I (tap_bit _ _ H _ _ _ (width_of _ _ _ C))) N)).
Qed.
Section Trace.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j k:nat).
Hypothesis L:DutTrace.legal init env s j.
Hypothesis W:forall t,(k<=t<=j)%nat -> held (fst(s t)).
Lemma current t:(k<=t<j)%nat ->
 request (fst(s t))=negb (sent (fst(s(S t)))).
Proof.
 intro T. pose proof (proj2 (step _ _ _ _ (prefix _ _ _ _ (S t) L ltac:(lia))
   (PipelineFillDelay.power _ _ _ _ _ L W t T))) as A.
 destruct (PipelineFillRun.continuous _ _ _ _ _ L W (S t) ltac:(lia)) as (_&_&_&B&_).
 rewrite B in A. rewrite A. destruct (sent (fst(s(S t))));reflexivity.
Qed.
Lemma progress t:(k<t<j)%nat ->
 sent (fst(s(S t)))=(ack (fst(s t)) || sent (fst(s t))).
Proof.
 intro T. pose proof (proj1 (step _ _ _ _ (prefix _ _ _ _ (S t) L ltac:(lia))
  (PipelineFillDelay.power _ _ _ _ _ L W t ltac:(lia)))) as E.
 rewrite (PipelineFillDelay.wb _ _ _ _ _ L W t ltac:(lia)) in E. exact E.
Qed.
Lemma outstanding t u:(k<t<=u /\ u<=j)%nat -> sent (fst(s t))=true -> sent (fst(s u))=true.
Proof.
 induction u as [|u IH];[lia|]. intros T S0. destruct (Nat.eq_dec t (S u)) as [->|X];[exact S0|].
 rewrite (progress u ltac:(lia)),(IH ltac:(lia) S0),orb_true_r. reflexivity.
Qed.
Theorem persistent t u:(k<=t<=u /\ u<j)%nat ->
 request (fst(s u))=true -> request (fst(s t))=true.
Proof.
 intros T U. rewrite (current u ltac:(lia)) in U. rewrite (current t ltac:(lia)).
 destruct (sent (fst(s(S t)))) eqn:E;[|reflexivity].
 rewrite (outstanding (S t) (S u) ltac:(lia) E) in U. discriminate U.
Qed.
Theorem accepted_wait t u:(k<t<=u /\ u<j)%nat ->
 ack (fst(s t))=true -> request (fst(s u))=false.
Proof.
 intros T A. assert (Y:sent (fst(s(S t)))=true) by (rewrite (progress t ltac:(lia)),A;reflexivity).
 rewrite (current u ltac:(lia)),(outstanding (S t) (S u) ltac:(lia) Y). reflexivity.
Qed.
End Trace.
End PipelineFillSend.
