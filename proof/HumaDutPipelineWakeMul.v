From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutBus.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge HumaDutReadZero.
From Huma Require Import HumaDutLoadCore.
Import Bus ReadZero LoadLogic.

From Huma Require Import HumaDutStqWrite.

From Huma Require Import HumaDutMatchDecodeBus.

From Huma Require Import HumaDutStqFastTypeQBWakeMulReg.

From Huma Require Import HumaDutPipelineWakeCarry HumaDutGprPermit HumaDutCsrPathRowLaunch
 HumaDutStqFastTypeQBWakeEmit HumaDutStqFastTypeQBHeldDest HumaDutStqFastTypeQBWakePlans
 HumaDutStqFastTypeQBWakeClass HumaDutStqFastTypeQBHeldFeedback HumaDutStqFastTypeQBWakeStart
 HumaDutStqFastTypeQPlain.
Module PipelineWakeMul.
Import StqFastTypeQBWakeMulReg MatchDecodeBus StqFastTypeQBWakePlans StqFastTypeQBWakeClass.
Theorem source init env s k b :
 DutTrace.legal init env s k -> (0<k)%nat -> flag (fst(s k)) (id (live b))=true ->
 exists u,(u<6)%nat /\ powered (env (Nat.pred k))=true /\
 flag (fst(s(Nat.pred k))) (CsrPathRowLaunch.emit u)=true /\
 StqFastTypeQBHeldDest.dest (fst(s(Nat.pred k))) u=top (fst(s k)) (key_ b).
Proof.
 destruct k as [|k];[lia|]. intros L P A. cbn [Nat.pred].
 destruct (DutEdge.at_edge _ _ _ _ L) as [a [J U]].
 destruct (MatchDecodeBus.reset _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d [H X]].
 destruct (registered _ _ _ _ _ _ H J U X A) as [Z [K Q]].
 rewrite Q. unfold top. destruct K as [[Y B]|[Y B]];rewrite B.
 - destruct (StqFastTypeQBHeldFeedback.high _ _ H (ReadZero.L 7242 507 208) (matchbit 0) (mult 0)
     ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;auto) Y) as [M C].
   exists O. split;[lia|]. split;[exact Z|]. split;[exact (StqFastTypeQBWakeEmit.receive _ _ O H ltac:(lia) M)|].
   symmetry. exact (full _ (StqWrite.cut (word (fst(s k)) 16304) 38 32) (bitSlice_bounds 158 165 (word (fst(s k)) 16304))).
 - destruct (StqFastTypeQBHeldFeedback.high _ _ H (ReadZero.L 7258 507 279) (matchbit 2) (mult 2)
     ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;auto) Y) as [M C].
   exists 2%nat. split;[lia|]. split;[exact Z|]. split;[exact (StqFastTypeQBWakeEmit.receive _ _ 2%nat H ltac:(lia) M)|].
   symmetry. exact (full _ (StqWrite.cut (word (fst(s k)) 16623) 38 32) (bitSlice_bounds 158 165 (word (fst(s k)) 16623))).
Qed.
Lemma owner init env s k b :
 DutTrace.legal init env s k -> StqFastTypeQPlain.no_atomic s k -> (0<k)%nat ->
 powered (env k)=true -> flag (fst(s k)) (id (live b))=true ->
 let v:=top (fst(s k)) (key_ b) in v<>0 ->
 exists n,StqFastTypeQBWakeStart.owner s k v n.
Proof.
 intros L N K Y A v V. destruct (source init env s k b L K A) as (u&U&R&E&W).
 destruct k as [|k];[lia|]. cbn [Nat.pred] in R,E,W.
 assert (P:(0<k)%nat).
 { destruct k as [|k];[rewrite (GprPermit.reset0 _ _ _ _ L) in R;discriminate|lia]. }
 destruct (PipelineWakeCarry.carry _ _ _ _ _ L N P U R Y E) as (D&G&T).
 rewrite W in T. fold v in T.
 eexists. split;[split;[split;[exact D|rewrite T;exact V]|exact T]|exact G].
Qed.
End PipelineWakeMul.
