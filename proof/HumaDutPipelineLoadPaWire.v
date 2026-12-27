From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutSelect HumaDutBus.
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

From Huma Require Import HumaDutStqWrite.
From Huma Require Import HumaDutArbBus HumaDutExLoadResponse.

From Huma Require Import HumaDutNpcDeepLdIqLsuDataPins.
From Huma Require Import HumaDutNpcDeepLdIqLsuTlPins.
From Huma Require Import HumaDutPipelineLoadPaSelect HumaDutNpcDeepLdIqLsuTlMux.
From Huma Require Import HumaDutExLoadMux.
Module PipelineLoadPaWire.
Import NpcDeepLdIqLsuTlPins NpcDeepLdIqLsuTlMux.
Local Opaque tap NpcDeepLdIqLsuDataPins.port.
Definition phys i:=snd (fst (aux i)).
Definition valid i:=snd (fst (fst (aux i))).
Definition data st i:=(flag st (id (valid i)),word st (id (phys i))).
Definition packet st q i:=let x:=word st (id (tap q i 0)) in
 (StqWrite.cut x 34 1=?1,StqWrite.cut x 1 32).
Lemma layout i:(14<=i<18)%nat ->
 ArbBus.field (bus_in i) 34 1=Some (Some (ExLoadMux.direct (valid i) 1)) /\
 ArbBus.field (bus_in i) 1 32=Some (Some (ExLoadMux.direct (phys i) 32)).
Proof.
 intro I. assert (i=14%nat \/ i=15%nat \/ i=16%nat \/ i=17%nat) as [->|[->|[->| ->]]] by lia;split;reflexivity.
Qed.
Section Run.
Variables (d st:State) (q:Z).
Hypotheses (H:observed d st) (Q:0<=q<64).
Lemma packet_mux i:(14<=i<18)%nat ->
 packet st q i=if target st q i then data st i else
 (if Nat.eqb i 14 then (false,0) else packet st q (i-1)).
Proof.
 intro I. destruct (wires _ _ Q I) as (_&_&_&_&D).
 destruct (payload i I) as (Y&W&F).
 pose proof (ArbBus.evaluate _ _ _ H Y) as X. rewrite W in X.
 assert (U:Select.good d st 35 (prior q i) (if Nat.eqb i 14 then 0 else word st (id (tap q (i-1) 0)))).
 { unfold prior. destruct (Nat.eqb_spec i 14);[split;[lia|reflexivity]|].
   destruct (wires q (i-1)%nat Q ltac:(lia)) as (_&_&_&_&D1).
   exact (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ D1)). }

 unfold packet. rewrite (ExLoadResponse.conditional _ _ H _ 35 _ _ _ _ _ _ ltac:(lia) D (gate _ _ _ H Q i I) X U).
 destruct (target _ _ _).
 - destruct (layout _ I) as [A B].
   rewrite (ArbBus.slice _ _ _ 34 1 _ H Y ltac:(lia) ltac:(lia) ltac:(rewrite W;lia) A),
     (ArbBus.slice _ _ _ 1 32 _ H Y ltac:(lia) ltac:(lia) ltac:(rewrite W;lia) B). reflexivity.
 - destruct (Nat.eqb i 14);reflexivity.
Qed.
Lemma actual :
 (PipelineLoadPaSelect.hit st q,PipelineLoadPaSelect.addr st q)=packet st q 17.
Proof. unfold packet. rewrite (proj1 (wires q 17 Q ltac:(lia))). reflexivity. Qed.
Definition winner i:=(14<=i<18)%nat /\ target st q i=true /\
 (forall u,(i<u<18)%nat -> target st q u=false).
Lemma at_port : PipelineLoadPaSelect.hit st q=true ->
 exists i,winner i /\ flag st (id (valid i))=true /\ PipelineLoadPaSelect.addr st q=word st (id (phys i)).
Proof.
 intro V. pose proof actual as A. rewrite V in A.
 rewrite (packet_mux 17 ltac:(lia)) in A. destruct (target st q 17) eqn:Y17.
 { exists 17%nat. split.
   - split;[lia|]. split;[exact Y17|]. intros u U. lia.
   - unfold data in A. injection A as X Z. exact (conj (eq_sym X) Z). }
 change ((true,PipelineLoadPaSelect.addr st q)=packet st q 16) in A.
 rewrite (packet_mux 16 ltac:(lia)) in A. destruct (target st q 16) eqn:Y16.
 { exists 16%nat. split.
   - split;[lia|]. split;[exact Y16|]. intros u U. assert (u=17%nat) as -> by lia;assumption.
   - unfold data in A. injection A as X Z. exact (conj (eq_sym X) Z). }
 change ((true,PipelineLoadPaSelect.addr st q)=packet st q 15) in A.
 rewrite (packet_mux 15 ltac:(lia)) in A. destruct (target st q 15) eqn:Y15.
 { exists 15%nat. split.
   - split;[lia|]. split;[exact Y15|]. intros u U. assert (u=16%nat \/ u=17%nat) as [->| ->] by lia;assumption.
   - unfold data in A. injection A as X Z. exact (conj (eq_sym X) Z). }
 change ((true,PipelineLoadPaSelect.addr st q)=packet st q 14) in A.
 rewrite (packet_mux 14 ltac:(lia)) in A. destruct (target st q 14) eqn:Y14.
 { exists 14%nat. split.
   - split;[lia|]. split;[exact Y14|]. intros u U. assert (u=15%nat \/ u=16%nat \/ u=17%nat) as [->|[->| ->]] by lia;assumption.
   - unfold data in A. injection A as X Z. exact (conj (eq_sym X) Z). }
 discriminate A.
Qed.
End Run.
End PipelineLoadPaWire.
