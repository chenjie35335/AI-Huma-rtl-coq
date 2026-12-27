From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore HumaDutReadZero HumaDutEdge.
Import LoadLogic ReadZero.

From Huma Require Import HumaNative HumaDutSelect HumaDutBus HumaDutStq HumaDutStqPack HumaDutStqUpdate HumaDutStqWrite
 HumaDutPack HumaDutEdge HumaDutInput HumaDutLdOwnerRead HumaDutLdOwnerPins HumaDutLdOwnerUpdate
 HumaDutExLoadAgCheck HumaDutExLoadAgPins HumaDutExLoadAgUpdate HumaDutExLoadArray HumaDutLoadAddress.
Import Select ReadZero Bus Stq StqPack StqUpdate StqWrite Pack LoadLogic LdOwnerRead LdOwnerPins LdOwnerUpdate
 ExLoadAgCheck ExLoadAgPins ExLoadAgUpdate.
Local Opaque ExLoadAgPins.route LdOwnerPins.route ExLoadArray.base.
From Huma Require Import HumaDutExLoadAgPath HumaDutExLoadAgSelect HumaDutArbBus HumaDutCsrPathIqLoadTag.
Import ExLoadAgPath ExLoadAgSelect CsrPathIqLoadTag.
Module CsrPathIqLoadSelect.
Theorem on_trace start env snapshots j q :
 DutTrace.legal start env snapshots j -> 0<=q<64 ->
 let st := fst (snapshots j) in accepted st q = true ->
 captured st q=word st (Stq.id (rob (selected st q))-17).
Proof.
 intros L B st Ac. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (ExLoadAgPath.verified _ B) as W. unfold ExLoadAgPath.test in W.
 set (u:=route q) in *. destruct W as (J & T & A & C & D & E).
 destruct srcs as (R0 & R1 & R2 & R3).
 pose proof (any d st H u _ T (proj1 (proj2 A)) (proj1 (proj2 C))
     (proj1 (proj2 D)) (proj1 (proj2 E)) Ac) as V.
 assert (Z: good d st 65 (RV.lit 65 0) 0) by (split;[lia|reflexivity]).
 destruct (emit d st H _ _ _ _ _ B R3 E Z) as [Y3 G3].
 destruct (emit d st H _ _ _ _ _ B R2 D Y3) as [Y2 G2].
 destruct (emit d st H _ _ _ _ _ B R1 C Y2) as [Y1 G1].
 destruct (emit d st H _ _ _ _ _ B R0 A Y1) as [Y0 G0].
 pose proof (Stq.result _ _ H _ _ _ _ (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 A)))))) (proj2 Y0)) as O.
 fold st in O. unfold captured,grab. rewrite <- J,O. unfold selected,choose. fold u.
 assert (F:forall x p n, good_src x -> ArbBus.field (fields x) 11 7=Some (Some (Tap (Stq.id (rob x)-17) 7 None p n)) ->
     cut (ArbBus.val st (fields x)) 11 7=word st (Stq.id (rob x)-17)).
 { intros x p n [X [U _]] K. exact (ArbBus.slice _ _ _ 11 7 _ H X ltac:(lia) ltac:(lia) ltac:(lia) K). }
 destruct (win st (s0 u)) eqn:S0;[exact (F src0 849%nat 415%nat R0 eq_refl)|].
 destruct (win st (s1 u)) eqn:S1;[exact (F src1 849%nat 386%nat R1 eq_refl)|].
 destruct (win st (s2 u)) eqn:S2;[exact (F src2 849%nat 357%nat R2 eq_refl)|].
 destruct (win st (s3 u)) eqn:S3;[exact (F src3 849%nat 328%nat R3 eq_refl)|discriminate].
Qed.
End CsrPathIqLoadSelect.
