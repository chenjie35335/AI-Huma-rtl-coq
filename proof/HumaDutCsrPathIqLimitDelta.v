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

From Huma Require Import HumaDutWbRobRetained.

From Huma Require Import HumaDutMatchDecodeBus HumaDutRobDoneEnqueue.

From Huma Require Import HumaDutTrapLogic HumaDutReadRoute.

From Huma Require Import HumaDutResetOffers HumaDutNpcNextCache HumaDutRobDoneOffers.
From Huma Require Import HumaDutCsrPathFreeOffer.

From Huma Require Import HumaDutCsrPathFreeReq.
From Huma Require Import HumaDutCsrPathFreeFire.
From Huma Require Import HumaDutCsrPathWawPins.
From Huma Require Import HumaDutCsrPathWawReady HumaDutSpecMap.
From Huma Require Import HumaDutStqFastTypeQBDSample HumaDutCsrPathWawProducer HumaDutStqFastTypeQBDByBranch HumaDutStqFastTypeQBDLookup HumaDutStqFastTypeQBDByPins.
From Huma Require Import HumaDutGprPermitFlow HumaDutCsrPathOldLaunch HumaDutCsrPathOldLookup HumaDutCsrPathOldTree
 HumaDutStateNextInput HumaDutStateNextFresh HumaDutStqWrite HumaDutPc.
From Huma Require Import HumaDutStore HumaDutBus.
Import NativeStore Bus.
From Huma Require Import HumaDutStqFastTypeQBFireRoute HumaDutGuard HumaNative.
From Huma Require Import HumaDutCsrPathIqHit HumaDutStqFastTypeQBValid HumaDutLoadAddress HumaDutSelect HumaDutPack.
Import Select Pack.
From Huma Require Import HumaDutCsrPathIqLimitProd HumaDutCsrPathIqLimitAdd HumaDutCsrPathLimitArrival
 HumaDutCsrPathLimitSum HumaDutRobDoneTally HumaDutStqFastTypeQBDVersion HumaDutCsrPathIqRatCount
 HumaDutSpecTimeline HumaDutMoveTree.
Module CsrPathIqLimitDelta.
Import CsrPathIqLimitProd CsrPathIqRatCount StqFastTypeQBDVersion CsrPathLimitSum.
Lemma aliases_at st v n :RobTally.tally (names st v) (S n)=
 Z.b2z (names st v O) + tally (StqFastTypeQBDLookup.mapped st) v n.
Proof.
 induction n as [|n IH];[cbn [RobTally.tally tally];lia|].
 cbn [RobTally.tally] in *.
 rewrite IH. cbn [tally]. unfold unit_at,StqFastTypeQBDLookup.mapped.
 rewrite Nat2Z.id. unfold names. destruct (word st (id (MoveTree.slot (S n)))=?v);cbn [Z.b2z];lia.
Qed.
Lemma start_at st v n :tally (read_at st O) v n<=RobTally.tally (names st v) (S (S n))+0.
Proof.
 cbn [read_at]. change (tally (StqFastTypeQBDLookup.mapped st) v n<=
   RobTally.tally (names st v) (S n)+Z.b2z (names st v (S n))+0).
 rewrite (aliases_at _ _ n). destruct (names st v O),(names st v (S n));cbn [Z.b2z];lia.
Qed.
Section Net.
Variables d st:State.
Hypothesis H:observed d st.
Variable v:Z.
Lemma advance j:(j<7)%nat -> tally (read_at st (S j)) v 31<=
 tally (read_at st j) v 31+Z.b2z (producer st j).
Proof.
 intro J. assert (D:(exists r,0<r<=Z.of_nat 31 /\ SpecMap.hit st r j=true) \/
  forall r,0<r<=Z.of_nat 31 -> SpecMap.hit st r j=false).
 { unfold SpecMap.hit. destruct (flag st (id (SpecMap.enable j)));[|right;reflexivity].
   set (r:=word st (id (SpecMap.dest j))).
   destruct (Z_lt_dec 0 r),(Z_le_dec r (Z.of_nat 31));try (right;intros a A;apply Z.eqb_neq;lia).
   left. exists r. split;[lia|apply Z.eqb_refl]. }
 destruct D as [(r&B&T)|X].
 - rewrite (CsrPathIqLimitProd.hit _ _ H _ _ J T).
   rewrite (adjust (read_at st j) (read_at st (S j)) v 31 r (SpecTimeline.allocation st j) B).
   + unfold unit_at. destruct (SpecTimeline.allocation st j=?v),(read_at st j r=?v);cbn [Z.b2z];lia.
   + intros a A. cbn [read_at]. unfold SpecMap.hit in *. apply andb_prop in T as [U V].
     apply Z.eqb_eq in V. now rewrite U,V.
 - rewrite (ext (read_at st (S j)) (read_at st j)).
   + destruct (producer st j);cbn [Z.b2z];lia.
   + intros a A. cbn [read_at]. now rewrite (X a A).
Qed.
Lemma bound m:(m<8)%nat -> tally (read_at st m) v 31<=CsrPathLimitArrival.bound st v m.
Proof.
 intro M. unfold CsrPathLimitArrival.bound. rewrite (CsrPathIqLimitAdd.older d st H m M).
 induction m as [|m IH].
 - exact (start_at st v 31).
 - specialize (IH ltac:(lia)). pose proof (advance m ltac:(lia)). cbn [RobTally.tally]. lia.
Qed.
End Net.
End CsrPathIqLimitDelta.
