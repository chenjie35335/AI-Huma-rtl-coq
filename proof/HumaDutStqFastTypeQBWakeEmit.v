From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaNative.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutBus.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
From Huma Require Import HumaDutLoadCore.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutReadRoute.

From Huma Require Import HumaDutArbKill.

From Huma Require Import HumaDutExAluEnable.
From Huma Require Import HumaDutArbKill HumaDutCsrIrq.
From Huma Require Import HumaDutStqFastTypeQBHeldFeedback HumaDutStqFastTypeQBHeldClass
 HumaDutCsrPathRowLaunch.

From Huma Require Import HumaDutStqFastTypeQBWakeBroadcast.
From Huma Require Import HumaDutStqFastTypeQBWakePlans.
From Huma Require Import HumaDutStqFastTypeQBWakePortAlu HumaDutStqFastTypeQBHeldDecode.
Module StqFastTypeQBWakeEmit.
Import CsrPathRowLaunch StqFastTypeQBWakePlans.
Definition killbit l:=nth l [(L 52773 408 65);(L 52809 428 196);(L 52845 449 15);(L 52882 462 69);(L 52903 477 208);(L 52924 493 37)] (L 0 0 0).
Definition over l:=nth l [(L 52772 405 115);(L 52808 425 215);(L 52844 446 87);(L 52881 458 87);(L 52902 475 85);(L 52923 487 190)] (L 0 0 0).
Lemma connected l:(l<6)%nat -> atwidth (over l) 1 /\
 drives (killbit l) 1 (la (node 236994) (op (over l))) /\
 drives (f (lane l)) 1 (VExprUniOp VUniNot (op (killbit l))).
Proof. intro I. do 6 (destruct l;[vm_compute;repeat split|]);lia. Qed.
Theorem receive d st l :
 observed d st -> (l<6)%nat -> flag st (id (matchbit l))=true -> flag st (emit l)=true.
Proof.
 intros H I E. pose proof (proj1 (StqFastTypeQBWakePortAlu.received _ _ _ H I E)) as Y.
 unfold src in Y.
 destruct (wires l I) as (O & P & R & V & A & T & B & K & C & U & F ).
 set (p:=lane l) in *.
 destruct (good_tap _ _ H 1 _ ltac:(lia) T) as [M D].
 destruct (bool1 _ M) as [x X]. rewrite X in D.
 pose proof (StqFastTypeQBWakeBroadcast.masked H false _ _ _ _ _ B (tap_bit _ _ H _ _ _ (width_of _ _ _ A)) D) as G.
 pose proof Y as Z. rewrite (ReadRoute.bit_value _ _ _ _ G),andb_true_iff in Z.
 pose proof (proj1 (StqFastTypeQBHeldFeedback.high _ _ H _ _ _ A (width_of _ _ _ R) V (proj1 Z))) as Run.
 pose proof (proj2 (StqFastTypeQBHeldFeedback.high _ _ H _ _ (L 32689 295 78) R (width_of _ _ _ O) P Run)) as W.
 pose proof (tap_bit _ _ H 89879 287 110 ltac:(vm_compute;auto)) as Fl.
 pose proof (tap_bit _ _ H 236994 849 1022 ltac:(vm_compute;auto)) as Br.
 pose proof (CsrIrq.lor _ _ H 94051 288 73 89879 236994 _ _ ltac:(vm_compute;reflexivity) Fl Br) as L0.
 pose proof (ArbKill.invert _ _ H 32689 295 78 _ _ ltac:(vm_compute;reflexivity) L0) as L1.
 change (flag st 32689=true) in W.
 rewrite (ReadRoute.bit_value _ _ _ _ L1),negb_true_iff,orb_false_iff in W.
 rewrite (proj1 W) in Fl. rewrite (proj2 W) in Br.
 destruct (connected _ I) as [W0 [W1 W2]].
 pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ W1 Br (tap_bit _ _ H _ _ _ W0)) as Q.
 pose proof (ArbKill.invert _ _ H _ _ _ _ _ W2 Q) as N.
 pose proof (ArbKill.invert _ _ H 53168 288 67 _ _ ltac:(vm_compute;reflexivity) Fl) as Bt.
 pose proof (tap_bit _ _ H _ _ _ (width_of _ _ _ B)) as R0. rewrite Y in R0.
 pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ C Bt R0) as M0.
 exact (ReadRoute.bit_value _ _ _ _ (CsrIrq.land _ _ H _ _ _ _ _ _ _ F M0 N)).
Qed.
Import ExAluEnable StqFastTypeQBHeldClass StqFastTypeQBHeldDecode StqFastTypeQBWakePlans.
Definition ok st l:=lane_bit 81794 (which st (port l))=1.
Theorem launch d st l :
 observed d st -> (l<6)%nat -> flag st (id (ack l))=true -> flag st (emit l)=true.
Proof.
 intros H I A. destruct (spec _ I) as (_&_&_&Y&_&C&B&_).
 exact (receive _ _ _ H I (proj1 (StqFastTypeQBHeldFeedback.high _ _ H _ _ _ B (width_of _ _ _ C) Y A))).
Qed.
Theorem fired d st l : observed d st -> (l<6)%nat -> flag st (id (ack l))=true ->
 ok st l -> flag st (id (fire (port l)))=true.
Proof.
 intros H I E X. pose proof (launch _ _ _ H I E) as F.
 rewrite <- (proj1 (spec _ I)) in F.
 destruct (proj1 (circuit _ I)) as (T & P & _ & _ & _ & _ & A & B & _).
 pose proof (good_tap _ _ H 5 _ ltac:(lia) T) as V.
 assert (Q:rd d st (id (type_ok (port l)))=value 1 (lane_bit 81794 (which st (port l)))).
 { apply (Frame.compute _ _ H _ _ _ _ _ _ A).
   exact (shift d st (RV.lit 32 81794) _ 81794 _ ltac:(split;[lia|reflexivity]) V). }
 unfold ok in X. rewrite X in Q. pose proof (logical _ _ H _ _ _ _ true B (tap_bit _ _ H _ _ _ P) Q) as Z.
 rewrite (ReadRoute.bit_value _ _ _ _ Z),F. reflexivity.
Qed.
End StqFastTypeQBWakeEmit.
