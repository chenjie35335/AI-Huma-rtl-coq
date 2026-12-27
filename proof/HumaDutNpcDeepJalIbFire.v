From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaNative.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From Huma Require Import HumaDutReadZero HumaDutPc.
Import Bus Pack Select ReadZero.

From Huma Require Import HumaDutMatchFtqLogic.

Import MatchFtqBus.

From Huma Require Import HumaDutLoadCore.
Import LoadLogic.
From Huma Require Import HumaDutCsrIrq.
Import ReadZero.

From Huma Require Import HumaDutReadRoute.

From Huma Require Import HumaDutNpcDeepJalIqKeep.
Import NpcDeepJalIqKeep.
From Huma Require Import HumaDutNpcDeepJalIqHeld HumaDutMatchFtqEdge HumaDutMatchFtqMask.
Module NpcDeepJalIbFire.
Definition fire st l:=Z.testbit (word st 108065) l.
Definition dup w e:=join (w+w) w e e.
Definition ready:=dup 4 (dup 2 (dup 1 (node 108053))).
Section Net.
Variables d st: State.
Hypothesis H:observed d st.
Lemma gate : word st 108065=if flag st 108053 then payload st else 0.
Proof.
 pose proof (tap_bit d st H 108053 359 240 ltac:(vm_compute;auto)) as T.
 change (ev d st (node 108053)=value 1 (Z.b2z (flag st 108053))) in T.
 pose proof (Pack.evaluate_join d st 1 _ _ _ _ ltac:(lia) T T) as P.
 pose proof (Pack.evaluate_join d st 2 _ _ _ _ ltac:(lia) P P) as Q.
 pose proof (Pack.evaluate_join d st 4 _ _ _ _ ltac:(lia) Q Q) as R.
 assert (V:good d st 8 ready (if flag st 108053 then 2^8-1 else 0)).
 { destruct (flag st 108053);split;try lia;exact R. }
 pose proof (bits d st H) as B.
 pose proof (same _ _ _ _ _ (wiring d st H 108065 8 360 182 _ _
   ltac:(exact (eq_refl : row_at cells 360 182=Some (assignment 108065 8 (VExprBinOp VBinBAnd packet ready))))
   ltac:(lia) (clear_bits d st 8 ltac:(lia) _ _ _ _ B V))) as W.
 rewrite W. destruct (flag st 108053);[|apply Z.land_0_r].
 replace (2^8-1) with (Z.ones 8) by reflexivity. rewrite Z.land_ones by lia. exact (Z.mod_small _ _ (proj1 B)).
Qed.
Lemma reduced : flag st 108076=negb (payload st=?0).
Proof.
 destruct (bits _ _ H) as [R E]. apply (ReadRoute.bit_value d st).
 apply (compute d st H 108076 1 348 13 (VExprUniOp VUniOr packet) _ ltac:(vm_compute;reflexivity)).
 unfold ev,RV.resize,RV.cast. cbn [evalExpr]. unfold ev in E. rewrite E.
 change (value 1 (Z.land ((Z.b2z (negb ((payload st mod 2^8)=?0)) mod 2) mod 2) 1)=value 1 (Z.b2z (negb (payload st=?0)))).
 rewrite (Z.mod_small _ _ R). destruct (payload st=?0);reflexivity.
Qed.
Theorem allocated l : 0<=l<8 -> fire st l=true ->
 NpcDeepJalIqHeld.valid st l /\ MatchFtqEdge.writes st (word st 255825)=true.
Proof.
 intros B. unfold fire. rewrite gate. destruct (flag st 108053) eqn:Y;[|rewrite Z.bits_0;discriminate].
 intro F. split.
 - rewrite assembled in F by lia. unfold NpcDeepJalIqHeld.valid,flag.
   destruct (NpcDeepJalIqHeld.found _ B) as [W _].
   pose proof (proj1 (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ W))) as V.
   change (0<=word st (lane l)<2^1) in V.
   destruct (ReadZero.bool1 _ V) as [[|] E];rewrite E in F |- *;[reflexivity|discriminate].
 - pose proof (CsrIrq.land _ _ H 108082 360 183 108053 108076 _ _ ltac:(vm_compute;reflexivity)
   (tap_bit _ _ H 108053 359 240 ltac:(vm_compute;auto)) (tap_bit _ _ H 108076 348 13 ltac:(vm_compute;auto))) as A.
   unfold MatchFtqEdge.writes,enabled,MatchFtqMask.tail.
   rewrite (ReadRoute.bit_value _ _ _ _ A),Y,reduced,Z.eqb_refl.
   destruct (payload st=?0) eqn:Z;[apply Z.eqb_eq in Z;rewrite Z,Z.bits_0 in F;discriminate|reflexivity].
Qed.
End Net.
End NpcDeepJalIbFire.
