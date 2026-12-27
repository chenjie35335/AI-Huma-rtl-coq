From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore HumaDutReadZero.
Import LoadLogic ReadZero.

From Huma Require Import HumaDutBus HumaDutLdOwnerPins HumaDutExLoadAgPins HumaDutExLoadArray.
Import ReadZero Bus LoadLogic LdOwnerPins ExLoadAgPins.
Local Opaque ExLoadAgPins.route LdOwnerPins.route ExLoadArray.base.
From Huma Require Import HumaDutNpcDeepLdFree.

From Huma Require Import HumaDutNpcDeepLdIqLsuDirect HumaDutNpcDeepLdMask HumaDutExLoadQueue.

From Huma Require Import HumaDutNpcDeepLdIqLsuBank.

From Huma Require Import HumaDutNpcDeepLdIqLsuMux HumaDutNpcDeepLdIqLsuPick HumaDutNpcDeepLdIqLsuWbp
 HumaDutNpcDeepLdIqLsuCapture HumaDutNpcDeepLdIqLsuClean HumaDutNpcDeepLdFree HumaDutNpcDeepLdKeep.
Module NpcDeepLdIqLsuPriority.
Import ReadZero NpcDeepLdMask ExLoadQueue NpcDeepLdIqLsuDirect
 NpcDeepLdIqLsuMux NpcDeepLdIqLsuCapture NpcDeepLdIqLsuClean.
Definition matches st q r:=flag st (id (live_in r)) && (word st (id (first r))=?q).
Definition inputs st q:=filter (matches st q) ExLoadQueue.lanes.
Definition supported st q:=
 match inputs st q with
 | []=>true
 | [r]=>take st r
 | _=>false
 end.
Lemma quiet d st q:observed d st -> 0<=q<64 -> NpcDeepLdKeep.state st q<>9 -> supported st q=true.
Proof.
 intros H Q A. unfold supported,inputs.
 assert (X:filter (matches st q) ExLoadQueue.lanes=[]).
 { destruct (filter _ _) as [|r rs] eqn:E;[reflexivity|].
   assert (I:In r (filter (matches st q) ExLoadQueue.lanes)) by (rewrite E;now left).
   rewrite filter_In in I. destruct I as [I J]. unfold matches in J. rewrite andb_true_iff,Z.eqb_eq in J.
   exact (False_rect _ (NpcDeepLdIqLsuWbp.masked _ _ _ _ H Q A I (proj1 J) (proj2 J))). }
 now rewrite X.
Qed.
Lemma matched_word d st q r:observed d st -> 0<=q<64 -> In r ExLoadQueue.lanes -> matches st q r=true ->
 NpcDeepLdIqLsuCapture.direct st q=true.
Proof.
 intros H Q I A.
 pose proof (proj1 (forallb_forall _ _) NpcDeepLdIqLsuWbp.bases (Z.to_nat q) ltac:(apply in_seq;lia)) as E.
 unfold NpcDeepLdIqLsuWbp.base in E. rewrite Z2Nat.id in E by lia. apply Z.eqb_eq in E.
 unfold NpcDeepLdIqLsuCapture.direct,NpcDeepLdIqLsuBank.val.
 rewrite E,(NpcDeepLdIqLsuDirect.actual _ _ H q Q). apply existsb_exists.
 change (In r (map data portset)) in I. apply in_map_iff in I as (c&<-&J).
 exists c. split;[exact J|]. destruct J as [<-|[<-|[<-|[<-|[]]]]];exact A.
Qed.
Lemma chosen st q cs r:filter (matches st q) (map data cs)=[r] ->
 fold_right (NpcDeepLdIqLsuMux.pick st q) 0 cs=word st (id (immediate r)).
Proof.
 induction cs as [|c cs IH];[discriminate|].
 cbn [map filter fold_right]. unfold NpcDeepLdIqLsuMux.pick at 1.
 change (matches st q (data c)) with (selected st q c).
 destruct (selected st q c);[intros E;inversion E;reflexivity|exact IH].
Qed.
Theorem exact_data d st q z:
 observed d st -> 0<=q<64 -> lane st q z -> NpcDeepLdFree.deferred st q=true ->
 supported st q=true -> stored st q=z.
Proof.
 intros H Q Z D A. unfold stored. rewrite D. cbn [andb].
 destruct (Z.eq_dec (NpcDeepLdKeep.state st q) 9) as [Y|Y].
 - destruct (NpcDeepLdIqLsuPick.source _ _ _ _ H Z Y) as (r&I&T&X&->).
   assert (J:matches st q r=true) by (unfold matches;rewrite T,X,Z.eqb_refl;reflexivity).
   rewrite (matched_word _ _ _ _ H Q I J),(delivered _ _ _ H Q).
   assert (M:In r (inputs st q)) by (apply filter_In;auto).
   unfold supported in A.
   destruct (inputs st q) as [|v [|w xs]] eqn:E;[contradiction| |discriminate].
   destruct M as [->|[]]. unfold ExLoadQueue.response. rewrite A.
   exact (chosen _ _ portset _ E).
 - rewrite (NpcDeepLdIqLsuWbp.direct _ _ _ H Q Y).
   symmetry. exact (NpcDeepLdIqLsuWbp.response _ _ _ _ H Q Y Z).
Qed.
End NpcDeepLdIqLsuPriority.
