From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
From Huma Require Import HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.

From Huma Require Import HumaDutArbBus HumaDutExLoadResponse.
From Huma Require Import HumaDutExMulCapture.
From Huma Require Import HumaDutPipelineWriteIndex.

From Huma Require Import HumaDutPipelineWriteDcl.
Import ExMulCapture.
From Huma Require Import HumaDutPipelineWriteCache.
Module PipelineWritePort.
Import PipelineWriteCache.
Definition switch:=L 177355 132 167.
Definition other:=ArbBus.Cat (ArbBus.Zero 1) (ArbBus.Wire 31 (direct (L 271576 874 324) 31)).
Lemma fourth d st: observed d st -> flag st 177375=true -> word st 177378=0 ->
 flag st 177374=true /\ word st 177376=word st 193226.
Proof.
 intros H E F.
 assert (T:atwidth switch 1 /\ atwidth (L 280993 358 490) 2 /\
  drives (L 177378 359 572) 2 (VExprCond (op switch) (RV.lit 2 1) (node 280993)) /\
  atwidth (L 271577 874 325) 1 /\ atwidth (live 17) 1 /\
  drives (L 177375 133 798) 1 (VExprCond (op switch) (node 271577) (op (live 17))) /\
  ArbBus.valid other /\ atwidth (reply 17) 32 /\
  drives (L 177376 133 799) 32 (VExprCond (op switch) (ArbBus.expr other) (op (reply 17))))
 by (vm_compute;repeat constructor;discriminate).
 destruct T as (A&B&C&D&G&K&N&P&R).
 pose proof (tap_bit _ _ H _ _ _ A) as U.
 pose proof (ExLoadResponse.conditional _ _ H _ 2 _ _ _ _ 1 _ ltac:(lia) C U
  ltac:(split;[lia|reflexivity]) (PhysicalPc.get _ _ H _ _ _ _ B)) as W.
 destruct (flag st (id switch)) eqn:Z.
 { change (word st 177378=1) in W. congruence. }
 split.
 - pose proof (ExLoadResponse.conditional _ _ H _ 1 _ _ _ _ _ _ ltac:(lia) K U
   (PhysicalPc.get _ _ H _ _ _ _ D) (PhysicalPc.get _ _ H _ _ _ _ G)) as J.
   change (word st 177375=word st 177374) in J.
   unfold flag in *. now rewrite <-J.
 - exact (ExLoadResponse.conditional _ _ H _ 32 _ _ _ _ _ _ ltac:(lia) R U
   (ArbBus.evaluate _ _ _ H N) (PhysicalPc.get _ _ H _ _ _ _ P)).
Qed.
Lemma source d st i q:observed d st -> (14<=i<18)%nat -> PipelineWriteDcl.returned st q i ->
 flag st (id (live i))=true /\ word st (id (snd (PipelineWriteIndex.route i)))=word st (id (reply i)).
Proof.
 intros H I (V&_&F&_). assert (A:i=14%nat \/ i=15%nat \/ i=16%nat \/ i=17%nat) by lia.
 destruct A as [->|[->|[->| ->]]];try exact (conj V eq_refl).
 exact (fourth _ _ H V F).
Qed.
Definition packet w q:=bitSlice w 31 32=0 /\ bitSlice w 0 6=q.
Lemma previous init env s p i q:DutTrace.legal init env s (S p) -> (14<=i<18)%nat ->
 PipelineWriteDcl.returned (fst(s(S p))) q i ->
 flag (fst(s(S p))) (id (hit i))=true /\ packet (word (fst(s(S p))) (id (slot i))) q.
Proof.
 intros L I X. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 destruct (source _ _ _ _ H I X) as [A B].
 destruct (selected _ _ _ H I (empty _ _ _ _ L) A) as [F Y].
 split;[exact F|]. rewrite <-Y,<-B. exact (conj (proj1 (proj2 X)) (proj1 (proj2 (proj2 (proj2 X))))).
Qed.
End PipelineWritePort.
