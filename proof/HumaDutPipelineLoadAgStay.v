From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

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
From Huma Require Import HumaDutLoadCore.
Import Bus ReadZero LoadLogic.

From Huma Require Import HumaDutStqWrite.

From Huma Require Import HumaDutReadRoute.

From Huma Require Import HumaDutRobDoneTally HumaDutRobDoneDispatch HumaDutRobDoneAllocation
 HumaDutRobDoneRetention HumaDutWbRobEdge HumaDutExLoadLatest HumaDutExLoadMaskCore
 HumaDutExLoadOrigin HumaDutExLoadAudit HumaDutExLoadLast HumaDutExLoadSteps HumaDutReadRoute.
Module PipelineLoadAgStay.
Import ExLoadOrigin ExLoadAudit ExLoadSteps.
Definition sender i := nth i [L 223706 436 949;L 223729 453 8;L 223748 455 297;L 223767 455 298;L 223786 455 299;L 223807 455 300;L 223826 455 301;L 223847 455 302] (L 0 0 0).
Definition en := L 58665 8 987.
Lemma pins i:(i<8)%nat ->
 id (sender i)=nth i RobTally.send 0 /\ atwidth (sender i) 1 /\ atwidth en 1 /\
 exists x p,In (x,p) rows /\ drives (trigger x) 1 (la (op (sender i)) (op en)) /\
 Bus.key (ExLoadMask.address (selector p))=nth i RobDispatch.destination 0 /\ offset (ExLoadMask.address (selector p))=Some 0.
Proof.
 intro I. destruct i as [|[|[|[|[|[|[|[|i]]]]]]]];try lia.
 all:split;[reflexivity|];split;[vm_compute;repeat constructor;discriminate|];split;[vm_compute;repeat constructor;discriminate|].
 - eexists;eexists;split;[apply (nth_error_In _ 7);reflexivity|vm_compute;repeat constructor].
 - eexists;eexists;split;[apply (nth_error_In _ 6);reflexivity|vm_compute;repeat constructor].
 - eexists;eexists;split;[apply (nth_error_In _ 5);reflexivity|vm_compute;repeat constructor].
 - eexists;eexists;split;[apply (nth_error_In _ 4);reflexivity|vm_compute;repeat constructor].
 - eexists;eexists;split;[apply (nth_error_In _ 3);reflexivity|vm_compute;repeat constructor].
 - eexists;eexists;split;[apply (nth_error_In _ 2);reflexivity|vm_compute;repeat constructor].
 - eexists;eexists;split;[apply (nth_error_In _ 1);reflexivity|vm_compute;repeat constructor].
 - eexists;eexists;split;[apply (nth_error_In _ 0);reflexivity|vm_compute;repeat constructor].
Qed.
Lemma skipped st q xs ps x p :
 ExLoadLatest.latest st q xs ps=None -> In (x,p) (List.combine xs ps) ->
 flag st (id (trigger x))=true -> ExLoadMask.target st (selector p)<>q.
Proof.
 revert ps. induction xs as [|u xs IH]; intros [|v ps] M K;try contradiction.
 cbn [ExLoadLatest.latest] in M. destruct (flag st (id (trigger u)) && (ExLoadMask.target st (selector v)=?q)) eqn:B;[discriminate|].
 destruct K as [Z|D];[|exact (IH _ M D)]. inversion Z;subst u v.
 intros E F. rewrite E,F,Z.eqb_refl in B. discriminate.
Qed.
Lemma kept d st n:observed d st -> (n<128)%nat ->
 ExLoadLast.unchanged st (Z.of_nat n) -> WbRobEdge.replaced st n=false.
Proof.
 intros H N [_ X]. rewrite (RobRetention.replaced _ _ N).
 destruct (RobAllocation.fire st n) eqn:A;[|reflexivity].
 destruct (proj1 (RobAllocation.exact_lane _ _ H _ N) A) as (i&[I F]&E).
 destruct (pins _ I) as (Y&B&C&x&p&P&D&Z&V).
 pose proof (ReadRoute.bit_value _ _ _ _ (logical _ _ H _ _ _ _ _ D (tap_bit _ _ H _ _ _ B) (tap_bit _ _ H _ _ _ C))) as G.
 rewrite Y in G. unfold RobTally.take in F. change 58665 with (id en) in F. rewrite F in G.
 exfalso. apply (skipped _ _ _ _ _ _ X P G).
 unfold ExLoadMask.target,pick. rewrite Z,V.
 exact (eq_trans (StqWrite.cut_zero _ 7 ltac:(lia)) E).
Qed.
End PipelineLoadAgStay.
