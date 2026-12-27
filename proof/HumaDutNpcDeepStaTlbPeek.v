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

From Huma Require Import HumaDutBus.
Import Bus.

From Huma Require Import HumaDutStq HumaDutStqArray.
Import Stq StqArray.
From Huma Require Import HumaDutStqRead.
From Huma Require Import HumaDutStqTrace.
Import StqTrace.

From Huma Require Import HumaDutWbRobReflect HumaDutWbRobMask.
From Huma Require Import HumaDutNpcDeepPartPeek HumaDutNpcDeepStaTlbArray HumaDutNpcDeepStaTlbPins HumaDutNpcDeepStaTlbOwner.
Module NpcDeepStaTlbPeek.
Import NpcDeepPartPeek.
Local Opaque array.
Definition route i:=nth i [StqRead.Channel (Pin 282257 510 1157) (Pin 191028 512 241) (Pin 191321 514 278) (Pin 191758 514 279) (Pin 364675 1 139) (Pin 192036 518 211) (Pin 364702 1 166);
StqRead.Channel (Pin 282246 510 1161) (Pin 203779 512 532) (Pin 203857 514 437) (Pin 203926 515 0) (Pin 364960 1 380) (Pin 204002 518 300) (Pin 364961 1 381);
StqRead.Channel (Pin 282235 510 1165) (Pin 208342 512 823) (Pin 208386 515 158) (Pin 208426 516 0) (Pin 364998 1 394) (Pin 208466 518 389) (Pin 364999 1 395)] (StqRead.Channel (Pin 282257 510 1157) (Pin 191028 512 241) (Pin 191321 514 278) (Pin 191758 514 279) (Pin 364675 1 139) (Pin 192036 518 211) (Pin 364702 1 166)).

Definition slot i:=nth i [(Pin 282257 510 1157);
(Pin 282246 510 1161);
(Pin 282235 510 1165)] ((Pin 282257 510 1157)).

Definition payload i:=nth i [(Pin 192476 520 299);
(Pin 204082 520 365);
(Pin 208499 520 431)] ((Pin 192476 520 299)).

Definition comp i:=NpcDeepStaTlbArray.comp (slot i).
Definition cert i:=NpcDeepStaTlbArray.cert (route i) (slot i) (payload i).
Definition pages:=[510;512;514;515;516;518;520]%nat.
Definition checks f i:=
 let r:=route i in
 WbRobReflect.shape_b f (pin_link (slot i)) 6 &&
 test f (StqRead.inv r) 7 (comp i) &&

 test f (StqRead.shifted r) 166 (port (id (StqRead.inv r))) &&
 test f (StqRead.middle r) 166 (VExprCond (ref (StqRead.signed_ok r)) (ref (StqRead.shifted r)) (ref (StqRead.missing r))) &&
 test f (payload i) 166 (VExprCond (StqRead.high r) (ref (StqRead.middle r)) (ref (StqRead.unknown r))).
Lemma verified:forallb (checks (WbRobMask.cache pages)) (seq 0 3)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma routes b : (b<3)%nat -> cert b.
Proof.
 intro I. pose proof (proj1 (forallb_forall _ _) verified b (proj2 (in_seq 3 0 b) ltac:(lia))) as M.
 unfold checks in M. rewrite !andb_true_iff in M. destruct M as [[[[A B] D] E] F].
 apply WbRobReflect.shape_ok in A. unfold WbRobMask.shape in A. rewrite WbRobMask.cache_ok in A.
 assert (C:drives (StqRead.signed_ok (route b)) 1 (StqRead.guard (route b))).
 { do 3 (destruct b;[vm_compute;reflexivity|]);lia. }
 refine (conj A (conj (accepts _ _ _ _ B) (conj C
    (conj (accepts _ _ _ _ D) _)))).
 assert (Y: StqRead.routed_input (StqRead.missing (route b)) /\ StqRead.routed_input (StqRead.unknown (route b))).
 { do 3 (destruct b;[vm_compute;repeat constructor|]);lia. }
 exact (conj (proj1 Y) (conj (proj2 Y) (conj (accepts _ _ _ _ E) (accepts _ _ _ _ F)))).
Qed.

Theorem tag init env s j i:DutTrace.legal init env s j -> (i<3)%nat ->
 let st:=fst(s j) in pick st 7 (NpcDeepStaTlbPins.rob (NpcDeepStaTlbOwner.lane_at i))=
 StqTrace.ff st (word st (id (slot i))) 15 7.
Proof.
 intros L I st. pose proof (NpcDeepStaTlbArray.tag _ _ _ (routes _ I) _ _ _ _ L) as T.
 do 3 (destruct i;[exact T|]);lia.
Qed.
End NpcDeepStaTlbPeek.
