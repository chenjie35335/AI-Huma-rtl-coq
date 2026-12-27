From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaNative HumaDutGuard.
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
From Huma Require Import HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutReadRoute.

From Huma Require Import HumaDutPipelineRetryPins.

Import PipelineRetryPins.
From Huma Require Import HumaDutPipelineRetryRoute.

From Huma Require Import HumaDutPipelineRetryCause.
From Huma Require Import HumaDutNpcDeepLdIqS2Priority.
From Huma Require Import HumaDutPipelineFillPins.
Import PipelineFillPins.
Module PipelineFillView.
Definition held st:=flag st 185496=true /\ flag st 177699=true.
Definition resident st:=flag st 271488=true /\ word st 271486=word st 185709.
Definition full st:=flag st 185242=true /\ word st 191938=0.
Section Observe.
Variables d st:State.
Hypothesis H:observed d st.
Lemma ready:flag st 185245=(flag st 271488 && (negb (flag st 185242) || negb (word st 191938 =? 0))).
Proof.
 destruct status as (V&D&P&R&N&O&G).
 assert (U:PhysicalGuard.read d st (id room) (negb (word st 191938 =? 0))).
 { apply (Frame.compute _ _ H _ _ _ _ _ _ R).
   destruct (PhysicalPc.get _ _ H _ _ _ _ V) as [K X].
   unfold ev,RV.resize,RV.cast,op,node. cbn [evalExpr sfbits]. unfold ev,rd in X. rewrite X.
   change (ev d st (RV.resize 1 (RV.lit 1 (Z.b2z (negb (word st 191938 mod 2^4=?0)))))=
     value 1 (Z.b2z (negb (word st 191938=?0)))).
   change (0<=word st 191938<2^4) in K. rewrite (Z.mod_small _ _ K). destruct (word st 191938=?0);reflexivity. }
 pose proof (PipelineRetryCause.invert _ _ H _ _ _ N (tap_bit _ _ H _ _ _ D)) as X.
 pose proof (PipelineRetryRoute.combine _ _ H _ (p 185243 271 18) room _ _ O X U) as A.
 exact (ReadRoute.bit_value _ _ _ _ (logical _ _ H _ _ _ _ _ G (tap_bit _ _ H _ _ _ P) A)).
Qed.
Lemma matched:PhysicalGuard.read d st 177695 (flag st 271488 && flag st 185496 && (word st 271486 =? word st 185709)).
Proof.
 destruct incoming as (X&Y&F&A&B&C&_).
 pose proof (logical _ _ H _ _ _ _ _ A (tap_bit _ _ H _ _ _ (proj1 (proj2 (proj2 status)))) (tap_bit _ _ H _ _ _ F)) as Q.
 pose proof (NpcDeepLdIqS2Priority.equal _ _ H _ 26 _ _ _ _ B (PhysicalPc.get _ _ H _ _ _ _ Y) (PhysicalPc.get _ _ H _ _ _ _ X)) as R.
 exact (logical _ _ H _ _ _ _ _ C Q R).
Qed.
Lemma occupancy:held st -> (flag st 177695=true -> flag st 185245=false).
Proof.
 intros [_ O] M. destruct incoming as (_&_&_&_&_&G&A&B&_).
 pose proof (logical _ _ H _ _ _ _ _ A (tap_bit _ _ H _ _ _ (width_of _ _ _ G)) (tap_bit _ _ H _ _ _ (width_of _ _ _ (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 status))))))))) as T.
 pose proof (ReadRoute.bit_value _ _ _ _ (PipelineRetryCause.invert _ _ H _ _ _ B T)) as V.
 change (flag st 177699=negb (flag st 177695 && flag st 185245)) in V.
 rewrite O,M,andb_true_l in V. symmetry in V. exact (proj1 (negb_true_iff _) V).
Qed.
Lemma stalled:held st -> resident st -> flag st 185245=false /\ full st.
Proof.
 intros F [P E]. pose proof (ReadRoute.bit_value _ _ _ _ matched) as K.
 rewrite P,(proj1 F),E,Z.eqb_refl in K.
 pose proof (occupancy F K) as D. split;[exact D|].
 rewrite ready,P,andb_true_l in D. apply orb_false_iff in D as [D R].
 exact (conj (proj1 (negb_false_iff _) D) (proj1 (Z.eqb_eq _ _) (proj1 (negb_false_iff _) R))).
Qed.
End Observe.
End PipelineFillView.
