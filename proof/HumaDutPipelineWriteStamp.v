From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutSelect HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge HumaDutReadZero.
From Huma Require Import HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.

From Huma Require Import HumaDutArbBus HumaDutExLoadResponse.
From Huma Require Import HumaDutExMulCapture HumaDutCapture.
From Huma Require Import HumaDutRobFlags.

From Huma Require Import HumaDutPipelineWriteDcl.
Import ExMulCapture.
From Huma Require Import HumaDutPipelineWriteCache HumaDutPipelineWritePort.
Import PipelineWriteCache PipelineWritePort.
From Huma Require Import HumaDutPipelineWriteReq.
Import PipelineWriteReq.

From Huma Require Import HumaDutPipelineWriteOwn HumaDutPipelineWriteRsPins.

Module PipelineWriteStamp.
Import PipelineWriteOwn.
Definition actual st i:=bitSlice (word st (id (slot i))) 6 10.
Definition parked_tag st i:=bitSlice (word st (id (saved i))) 6 10.
Lemma stamp init env s j i q:DutTrace.legal init env s (S j) -> (14<=i<18)%nat ->
 PipelineWriteDcl.returned (fst(s(S j))) q i ->
 actual (fst(s(S j))) i=pick (fst(s(S j))) 4 (PipelineWriteRsPins.stamp i).
Proof.
 intros L I T. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 destruct (PipelineWritePort.source _ _ _ _ H I T) as [A B].
 destruct (PipelineWriteCache.selected _ _ _ H I (PipelineWriteCache.empty _ _ _ _ L) A) as [F Y].
 unfold actual. rewrite <-Y,<-B. reflexivity.
Qed.
Lemma feedback init env s j i q:DutTrace.legal init env s (S j) -> (14<=i<18)%nat ->
 packet (word (fst(s(S j))) (id (slot i))) q ->
 actual (fst(s(S j))) i=bitSlice (word (fst(s j)) (id (next (row i)))) 6 10.
Proof.
 intros L I P. destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]].
 destruct (checked _ I) as (C&D&A&B&_). pose proof (Capture.capture _ _ _ H U _ _ _ C) as E.
 change (word (fst(s(S j))) (id (slot i))=word (fst(s j)) (id (data (row i)))) in E.
 unfold actual. rewrite E,(ExLoadResponse.conditional _ _ H _ 32 _ _ _ _ 2147483648 _ ltac:(lia) D
  (RobFlags.bit_at _ _ H _ A) ltac:(split;[lia|reflexivity]) (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ B))) in P|-*.
 destruct (pick _ _ _ =?1);[destruct P as [T _];vm_compute in T;discriminate|reflexivity].
Qed.
Lemma pla_value d st i:observed d st -> (14<=i<18)%nat ->
 (i=17%nat -> flag st 177400=false) -> flag st (id (gate (row i)))=true ->
 bitSlice (word st (id (next (row i)))) 6 10=word st (id (extra (row i))).
Proof.
 intros H I N F. destruct (checked _ I) as (_&_&_&D&T&_&_&_&R&_&_&_&V).
 pose proof (ArbBus.evaluate _ _ _ H V) as W.
 assert (S0:Select.good d st 32 (PipelineWriteReq.source i) (ArbBus.val st (pla i))).
 { unfold PipelineWriteReq.source. destruct (Nat.eqb_spec i 17) as [E|E];[|exact W]. subst i.
   specialize (N eq_refl).
 assert (TV:atwidth owner 1 /\ atwidth tag 4 /\
   drives (L 177403 809 565) 1 (VExprCond (op owner) (RV.lit 1 1) (op (send (row 17)))) /\
   drives (L 177405 809 566) 32 (VExprCond (op owner) prefix (ArbBus.expr (pla 17))))
 by (vm_compute;repeat constructor;discriminate).
 destruct TV as (C&D0&G&K).
 pose proof (tap_bit _ _ H _ _ _ C) as Y.
 destruct (PhysicalPc.get _ _ H _ _ _ _ D0) as [J Z].
 assert (P: Select.good d st 32 prefix (parts 134217728 (word st (id tag)) 28 4)).
 { split;[exact (ArbBus.range _ _ 28 4 ltac:(lia) ltac:(lia))|].
   exact (join_value d st 28 4 (RV.lit 28 134217728) (op tag) 134217728 (word st (id tag)) ltac:(lia) ltac:(lia) eq_refl Z). }
 pose proof (ExLoadResponse.conditional _ _ H _ 32 _ _ _ _ _ _ ltac:(lia) K Y P W) as X.
 destruct (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ K)) as [D1 D2].
 rewrite X in D1,D2.

   change (flag st (id owner)=false) in N. rewrite N in D1,D2. exact (conj D1 D2). }
 rewrite (ExLoadResponse.conditional _ _ H _ 32 _ _ _ _ _ _ ltac:(lia) D
   (tap_bit _ _ H _ _ _ (width_of _ _ _ R)) S0 (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ T))),F.
 exact (ArbBus.slice _ _ (pla i) 6 4 (Some (direct (extra (row i)) 4)) H V
   ltac:(lia) ltac:(lia) ltac:(change (10<=32);lia) ltac:(reflexivity)).
Qed.
End PipelineWriteStamp.
