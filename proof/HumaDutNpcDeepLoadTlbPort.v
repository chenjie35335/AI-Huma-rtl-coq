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
From Huma Require Import HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.

From Huma Require Import HumaDutArbBus HumaDutExLoadResponse.

From Huma Require Import HumaDutNpcDeepStaTlbMode.
Import NpcDeepStaTlbMode.

Import HumaNative.

From Huma Require Import HumaDutPtwNextDPaths HumaDutExMulCapture.
Import ArbBus PtwDPaths ExMulCapture.

From Huma Require Import HumaDutNpcDeepStaTlbChain.
Import NpcDeepStaTlbChain.

From Huma Require Import HumaDutNpcDeepLoadTlbPack HumaDutNpcDeepLoadTlbLane.
Import NpcDeepLoadTlbPack.

From Huma Require Import HumaDutNpcDeepLoadTlbReply HumaDutNpcDeepLoadTlbHits.
Module NpcDeepLoadTlbPort.
Import NpcDeepLoadTlbLane NpcDeepLoadTlbHits.
Definition response i:=if Nat.eqb i 0 then l 288467 744 539 else if Nat.eqb i 1 then l 287176 782 613 else if Nat.eqb i 2 then l 286619 787 149 else l 285999 794 705.
Definition hit_address st i:=pa st (source i).
Definition walk_address st i:=word st (id (response i)).
Definition cached st i:=flag st (id (hit (wires i))).
Definition fulltap x:=ExMulCapture.direct x 1.
Lemma controls i:(i<4)%nat ->
 let r:=wires i in
 atwidth (hit r) 1 /\ atwidth (response i) 32 /\
 drives (result r) 32 (VExprCond (op (hit r)) (expr (packed (source i) (cols i))) (op (response i))) /\
 guards i=[(fulltap (hit r),true);(fulltap (noncanon r),false);(fulltap (off r),false)].
Proof. destruct i as [|[|[|[|i]]]];intro I;try lia;vm_compute;repeat constructor;discriminate. Qed.
Lemma sense_of d st x:observed d st -> atwidth x 1 ->
 sense st (place (fulltap x) 0)=flag st (id x).
Proof.
 intros H X. pose proof (proj1 (PhysicalPc.get _ _ H _ _ _ _ X)) as V.
 change (Z.testbit (word st (id x)) 0=(word st (id x)=?1)).
 assert (word st (id x)=0 \/ word st (id x)=1) as [->| ->] by lia;reflexivity.
Qed.
Lemma chosen d st i:observed d st -> routed d st -> (i<4)%nat ->
 NpcDeepLoadTlbLane.valid st (path_at i) -> NpcDeepStaTlbMode.direct st=false ->
 NpcDeepLoadTlbReply.selected st i=if cached st i then hit_address st i else walk_address st i.
Proof.
 intros H U I V D. destruct (controls _ I) as (A&B&C&Q).
 pose proof (NpcDeepLoadTlbPack.restore pages ins (source i) (guards i) (cols i)
   (proj1 (forallb_forall _ _) verify_all i ltac:(apply in_seq;lia))) as P.
 pose proof (evaluate _ _ _ H (valid_ok _ (proj1 (andb_prop _ _ P)))) as E.
 unfold NpcDeepLoadTlbReply.selected,cached.
 rewrite (ExLoadResponse.conditional _ _ H _ 32 _ _ _ _ _ _ ltac:(lia) C
   (tap_bit _ _ H _ _ _ A) E (PhysicalPc.get _ _ H _ _ _ _ B)).
 destruct (flag st (id (hit (wires i)))) eqn:F;[|reflexivity].
 apply (exact_pa _ _ _ H U I). rewrite Q. cbn [agree].
 destruct (NpcDeepLoadTlbReply.accepted _ _ _ H U I V D) as [W [N _]].
 destruct (NpcDeepLoadTlbLane.checked _ I) as (_&_&_&X&Y&_).
 rewrite (sense_of _ _ _ H A),(sense_of _ _ _ H Y),(sense_of _ _ _ H X). auto.
Qed.
End NpcDeepLoadTlbPort.
