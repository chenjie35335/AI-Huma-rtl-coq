From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore.
Import Frame NativeStore.
From Huma Require Import HumaDutBus.
Import Bus.
From Huma Require Import HumaDutLoadCore.

From Huma Require Import HumaDutStq.
Import Stq.

From Huma Require Import HumaDutStqWrite.
Import StqWrite.
From Huma Require Import HumaDutStqDataStage.
Import StqDataStage.
From Huma Require Import HumaDutPipelineExec.

From Huma Require Import HumaDutStqDataReg.
From Huma Require Import HumaDutStqStaStage HumaDutStqStaReg.
Module NpcDeepLdIqStaLatch.
Import StqStaStage.
Import StqDataReg.
Definition dest p:=Pin (first p+2) 849 (Z.to_nat (first p+2-235972)).
Lemma issue_value st p :
 cut (contents st (issue p)) 109 1=cut (word st (id (uop p))) 126 1.
Proof.
 unfold issue. fields. exact (nested _ 125 3 1 1 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
Qed.
Lemma hold_value st p :
 cut (contents st (hold p)) 109 1=cut (word st (id (dest p))) 0 1.
Proof. unfold hold,StqStaStage.previous. fields. reflexivity. Qed.
Lemma packet_value st p :
 cut (contents st (packet p)) 109 1=cut (word st (id (picked p))) 109 1.
Proof. unfold packet. fields. exact (nested _ 58 199 51 1 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)). Qed.
Definition next_value st p (b:bool) :=
 if b then if flag_of st (advance p) then cut (word st (id (uop p))) 126 1 else cut (word st (id (dest p))) 0 1 else 0.
Lemma d_input d st p b :
 observed d st -> cert p -> rd d st 2=value 1 (Z.b2z b) ->
 cut (word st (id (next p))) 109 1=next_value st p b.
Proof.
 intros H (A & N & B & C & F & R & S & _) I.
 destruct (PipelineExec.select_packet _ _ (advance p) (picked p) (next p)
    (issue p) (hold p) (packet p) 257 b H A B C F eq_refl eq_refl eq_refl ltac:(lia) R S I)
   as [V D]. rewrite D. destruct b;[|reflexivity].
 rewrite packet_value,V. unfold next_value.
 destruct (flag_of st (advance p));[apply issue_value|apply hold_value].
Qed.
Theorem step start env snapshots j s :
 DutTrace.legal start env snapshots (S j) -> member_port s ->
 let p:=s in
 word (fst(snapshots (S j))) (id (dest p))=next_value (fst(snapshots j)) p (LoadLogic.flag (env j) 2).
Proof.
 intros L I p. pose proof (StqStaReg.checked _ I) as C. fold p in C.
 refine (PipelineExec.step start env snapshots j (fun st=>word st (id (dest p)))
    (fun st=>cut (word st (id (next p))) 109 1) (fun st=>next_value st p) L
    _ (fun d st b H=>d_input d st p b H C)).
 intros d st a H U.
 apply (PipelineExec.latch _ _ _ (next p) (dest p) 257 109 1 H U
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) (proj1 (proj2 C))).
 unfold p. destruct I as [<-|[<-|[<-|[]]]];vm_compute;reflexivity.
Qed.
End NpcDeepLdIqStaLatch.
