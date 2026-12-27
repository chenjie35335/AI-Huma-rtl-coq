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
From Huma Require Import HumaDutBus HumaDutSlots.
Import Bus.
From Huma Require Import HumaDutPriority.

From Huma Require Import HumaDutCsrEvent.

From Huma Require Import HumaDutStqProtocol HumaDutLoadHistory.
From Huma Require Import HumaDutIrqWinner HumaDutGprOrigin HumaDutGprOriginMatch
 HumaDutStqFastTypeQNoA.
From Huma Require Import HumaDutPipelineStore.
From Huma Require Import HumaDutPipelineStore.

From Huma Require Import HumaDutPipelineLoadUnique HumaDutPipelineWakeStore HumaDutPipelineWakeFind
 HumaDutStqFastTypeQBPayload HumaDutStqFastTypeQBPayloadAge HumaDutStqDataVersion HumaDutStqDataTag
 HumaDutStateNextLocal HumaDutPipelineSv32Store.
Module PipelineStoreUnique.
Import StqFastTypeQBPayload StqFastTypeQBPayloadAge StqDataVersion PipelineWakeFind.
Definition inputs env s j i x :=
 let v:=rs2 (fst(s j)) j i x in
 snd v<>0 -> StqFastTypeQNoA.rv32im s (S j) /\
 forall t b,span env s j i (S t) b ->
 forall k l,last (std s j i) (S t) j k l ->
 forall p n u,(p<k /\ u<18)%nat -> pulse s t (snd v) p n u ->
 PipelineLoadUnique.conditions s (stamp p u) n.
Theorem supported init env s j i x:
 DutTrace.legal init env s (S j) -> inputs env s j i x -> PipelineStore.supported env s j i x.
Proof.
 intros L A. left;right;right;right. unfold PipelineWakeStore.inputs. cbv zeta.
 intros NZ. destruct (A NZ) as [R C].
 pose proof (StqFastTypeQNoA.plain _ _ _ _ L R) as N. split;[exact N|].
 intros t b B k l V p n u P Y.
 pose proof (proj1 V) as Time.
 assert (Power:DutTrace.signal (env (S p)) reset_n_id 1 1).
 { destruct (lt_dec p t) as [Q|Q].
   - destruct Y as (_&_&_&_&_&G).
     exact (StateNextLocal.nonzero_running _ _ _ _ _ (StqDataTag.prefix _ _ _ _ (S(S p)) L ltac:(lia))
      (proj1 (proj1 (G (S(S p)) ltac:(lia))))).
   - exact (proj1 (proj1 (proj2 (proj1 (proj1 B))) (S p) ltac:(lia))). }
 destruct (PipelineWakeFind.selected init env s (S j) t _ p n u L N ltac:(lia) Power (proj2 P) Y)
   as [T [_ [z M]]].
 exact (PipelineLoadUnique.permitted init env s (S j) (stamp p u) n _ z L N ltac:(lia) M (C t b B k l V p n u P Y)).
Qed.
Section Report.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env(S j)) old i.
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Hypothesis F:word old 89879=0.
Hypothesis I:IrqWinner.admits old.
Hypothesis K:StqProtocol.stores (LoadHistory.key x)=true.
Theorem data : PhysicalEvent.passes st 25 -> inputs env s j i x -> PhysicalEvent.passes st 23.
Proof.
 intros G A. destruct (proj1 (PipelineSv32Store.store25 _ _ _ _ L E N F I K) G) as (V&B&D).
 refine (PipelineSv32Store.priority _ _ _ _ L E N F I K 23%nat V B D _ _ _);try lia.
 intro. right. exact (supported _ _ _ _ _ _ L A).
Qed.
End Report.
End PipelineStoreUnique.
