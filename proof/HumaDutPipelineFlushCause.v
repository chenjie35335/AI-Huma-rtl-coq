From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect.
Import Frame NativeStore Pack Select.
From Huma Require Import HumaDutBus HumaDutSlots.
Import Bus.

From Huma Require Import HumaDutLoadCore HumaDutCsrIrq HumaDutReadRoute HumaDutRobFlags
 HumaDutTrapPriority HumaDutPriority HumaDutRobDone HumaDutEdge HumaDutResult.
Import LoadLogic.
Module PipelineFlushCause.
Import RobFlags.
Definition serial st i:=kind st i=7 \/ kind st i=12 \/ kind st i=13 \/
 kind st i=14 \/ kind st i=15 \/ on st i 5=true.

Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.

Lemma requests :
 flag st 89876=((((((((kind st 0=?7) || (kind st 0=?9)) || (kind st 0=?14)) ||
 (kind st 0=?15)) || (kind st 0=?12)) || (kind st 0=?13)) || (kind st 0=?10)) ||
 flag st 89894 || on st 0 5).
Proof.
 pose proof (TrapPriority.kind_eq _ _ H 89882 292 7 ltac:(vm_compute;reflexivity) ltac:(lia)) as U.
 pose proof (TrapPriority.kind_eq _ _ H 89893 296 9 ltac:(vm_compute;reflexivity) ltac:(lia)) as V.
 pose proof (TrapPriority.kind_eq _ _ H 89880 290 14 ltac:(vm_compute;reflexivity) ltac:(lia)) as W.
 pose proof (TrapPriority.kind_eq _ _ H 89881 291 15 ltac:(vm_compute;reflexivity) ltac:(lia)) as X.
 pose proof (TrapPriority.kind_eq _ _ H 89883 293 12 ltac:(vm_compute;reflexivity) ltac:(lia)) as Y.
 pose proof (TrapPriority.kind_eq _ _ H 89884 294 13 ltac:(vm_compute;reflexivity) ltac:(lia)) as Z.
 pose proof (TrapPriority.kind_eq _ _ H 89877 289 10 ltac:(vm_compute;reflexivity) ltac:(lia)) as T.
 pose proof (tap_bit _ _ H 89894 250 235 ltac:(vm_compute;auto)) as K.
 pose proof (gate_or _ _ H 89869 222 267 89882 89893 _ _ ltac:(vm_compute;reflexivity) U V) as A.
 pose proof (gate_or _ _ H 89870 247 157 89869 89880 _ _ ltac:(vm_compute;reflexivity) A W) as A1.
 pose proof (gate_or _ _ H 89871 250 236 89870 89881 _ _ ltac:(vm_compute;reflexivity) A1 X) as A2.
 pose proof (gate_or _ _ H 89872 251 84 89871 89883 _ _ ltac:(vm_compute;reflexivity) A2 Y) as A3.
 pose proof (gate_or _ _ H 89873 266 47 89872 89884 _ _ ltac:(vm_compute;reflexivity) A3 Z) as A4.
 pose proof (gate_or _ _ H 89874 267 630 89873 89877 _ _ ltac:(vm_compute;reflexivity) A4 T) as A5.
 pose proof (gate_or _ _ H 89875 268 60 89874 89894 _ _ ltac:(vm_compute;reflexivity) A5 K) as A6.
 pose proof (RobFlags.field_at d st H 0 5 ltac:(lia) ltac:(lia)) as J.
 exact (ReadRoute.bit_value _ _ _ _ (RobFlags.either d st H (Result.P 89876 268 463)
    (node 89875) (RobFlags.field 0 5) _ _ ltac:(vm_compute;reflexivity) A6 J)).
Qed.
Lemma gate : CsrIrq.taken st=false ->
 flag st 89879=(flag st 58453 && flag st 89876).
Proof.
 intro T. pose proof (proj1 (CsrIrq.actual d st H)) as A.
 pose proof (tap_bit _ _ H 58453 279 522 ltac:(vm_compute;auto)) as G.
 pose proof (CsrIrq.lor d st H 58454 286 41 58447 58453 _ _ ltac:(vm_compute;reflexivity) A G) as U.
 pose proof (CsrIrq.lor d st H 89878 269 585 89876 58447 _ _ ltac:(vm_compute;reflexivity)
   (tap_bit _ _ H 89876 268 463 ltac:(vm_compute;auto)) A) as W.
 pose proof (CsrIrq.land d st H 89879 287 110 58454 89878 _ _ ltac:(vm_compute;reflexivity) U W) as R.
 rewrite (ReadRoute.bit_value _ _ _ _ R),T,orb_false_r. reflexivity.
Qed.
Lemma cause : CsrIrq.taken st=false -> CsrIrq.synchronous st=false ->
 word st 89879<>0 -> flag st 58453=true /\ exceptions st 0=false /\ kind st 0<>10 /\ serial st O.
Proof.
 intros T S F. assert (G:flag st 89879=true).
 { destruct (flag st 89879) eqn:Z;[reflexivity|].
   pose proof (tap_bit _ _ H 89879 287 110 ltac:(vm_compute;auto)) as X. rewrite Z in X.
   exfalso. apply F. unfold word. rewrite (proj2 (PhysicalGuard.field _ _ _ _ X)). reflexivity. }
 rewrite (gate T),andb_true_iff in G. destruct G as [A B].
 unfold CsrIrq.synchronous in S.
 pose proof (ReadRoute.bit_value _ _ _ _ (TrapPriority.kind_eq _ _ H 89877 289 10
   ltac:(vm_compute;reflexivity) ltac:(lia))) as K.
 rewrite A,B,K in S. change (flag st 89894 || (kind st 0=?10)=false) in S.
 rewrite orb_false_iff in S. destruct S as [C D].
 split;[exact A|]. split;[now rewrite <- (control_logic _ _ H)|].
 split;[now apply Z.eqb_neq|].
 pose proof C as X. rewrite (control_logic _ _ H) in X. unfold exceptions in X.
 apply orb_false_iff in X as [_ X]. rewrite requests,X,D,C,!orb_true_iff,!Z.eqb_eq in B.
 unfold serial. intuition discriminate.
Qed.
End Circuit.
Theorem detail init env s j i :
 DutTrace.legal init env s (S j) -> let old:=fst(s j) in
 Priority.event (env j) (env(S j)) old i ->
 CsrIrq.taken old=false -> CsrIrq.synchronous old=false -> word old 89879<>0 ->
 i=O /\ exceptions old i=false /\ kind old i<>10 /\ serial old i.
Proof.
 intros L old E T S F. destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
 destruct (cause d old H T S F) as [G Y].
 destruct (RobDone.event _ _ _ _ _ L E) as (_&_&_&_&_&A).
 destruct (A G) as [-> _]. auto.
Qed.
Theorem event init env s j i :
 DutTrace.legal init env s (S j) -> let old:=fst(s j) in
 Priority.event (env j) (env(S j)) old i ->
 CsrIrq.taken old=false -> CsrIrq.synchronous old=false -> word old 89879<>0 ->
 i=O /\ serial old i.
Proof.
 intros L old E T S F. destruct (detail _ _ _ _ _ L E T S F) as [J [_ [_ B]]]. auto.
Qed.
End PipelineFlushCause.
