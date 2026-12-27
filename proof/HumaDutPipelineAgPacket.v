From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutSelect.
Import Frame Select.
From Huma Require Import HumaDutBus.
Import Bus.

From Huma Require Import HumaDutLdOwnerHistory.
From Huma Require Import HumaDutExLoadAgSelect HumaDutExLoadAgPath.
From Huma Require Import HumaDutStq.

Import Stq ExLoadAgPath ExLoadAgSelect.
From Huma Require Import HumaDutNpcDeepLdLine.
Import NpcDeepLdLine.
From Huma Require Import HumaDutNpcDeepLdSignal HumaDutNpcDeepLdIqGrant HumaDutPipelineAgSeen HumaDutPipelineL1Unique.
Module PipelineAgPacket.
Definition lane i:=match i with O=>lane3|S O=>lane2|S(S O)=>lane1|_=>lane0 end.
Lemma belongs i:(i<4)%nat -> In (lane i) ports.
Proof. intro I. do 4 (destruct i;[unfold ports;cbn [lane In];tauto|]);lia. Qed.
Lemma number i:(i<4)%nat -> NpcDeepLdIqGrant.index (lane i)=(3-i)%nat.
Proof. intro I. do 4 (destruct i;[reflexivity|]);lia. Qed.
Lemma position_at st i:(i<4)%nat -> word st (id (position (lane i)))=PipelineL1Unique.at_ag st i.
Proof. intro I. do 4 (destruct i;[reflexivity|]);lia. Qed.
Theorem selected d st q i : observed d st -> 0<=q<64 -> (i<4)%nat ->
 win st (PipelineAgSeen.member i q)=true ->
 fires st (lane i) q /\ packet st (src (lane i))=LdOwnerHistory.identity st q.
Proof.
 intros H B I S.
 pose proof (ExLoadAgPath.verified _ B) as W. unfold ExLoadAgPath.test in W.
 pose proof (proj1 (forallb_forall _ _) NpcDeepLdLine.checked (Z.to_nat q) ltac:(apply in_seq;lia)) as Y.
 unfold NpcDeepLdLine.test in Y. rewrite Z2Nat.id in Y by lia. cbv zeta in Y.
 apply andb_prop in Y as [Y Y3]. apply andb_prop in Y as [Y Y2]. apply andb_prop in Y as [Y0 Y1].
 set (u:=ExLoadAgPath.route q) in *. destruct W as (J & T & A & C & D & E).
 destruct srcs as (R0 & R1 & R2 & R3).
 assert (Z: good d st 65 (RV.lit 65 0) 0) by (split;[lia|reflexivity]).
 destruct (emit d st H _ _ _ _ _ B R3 E Z) as [W3 G3].
 destruct (emit d st H _ _ _ _ _ B R2 D W3) as [W2 G2].
 destruct (emit d st H _ _ _ _ _ B R1 C W2) as [W1 G1].
 destruct (emit d st H _ _ _ _ _ B R0 A W1) as [W0 G0].
 destruct i as [|[|[|[|i]]]];try lia.
 - exact (conj (NpcDeepLdLine.equal d st H _ _ _ _ B Y3 (NpcDeepLdSignal.part d st H _ _ _ _ B R3 E S)) (G3 S)).
 - exact (conj (NpcDeepLdLine.equal d st H _ _ _ _ B Y2 (NpcDeepLdSignal.part d st H _ _ _ _ B R2 D S)) (G2 S)).
 - exact (conj (NpcDeepLdLine.equal d st H _ _ _ _ B Y1 (NpcDeepLdSignal.part d st H _ _ _ _ B R1 C S)) (G1 S)).
 - exact (conj (NpcDeepLdLine.equal d st H _ _ _ _ B Y0 (NpcDeepLdSignal.part d st H _ _ _ _ B R0 A S)) (G0 S)).
Qed.
End PipelineAgPacket.
