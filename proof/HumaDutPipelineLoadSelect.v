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
From Huma Require Import HumaDutReadRoute.

From Huma Require Import HumaDutExLoadAgSelect HumaDutStq.

From Huma Require Import HumaDutPipelineWriteDc HumaDutNpcDeepLdWires HumaDutNpcDeepLdEval
 HumaDutNpcBankCheck.
Import NpcBankCheck NpcDeepLdEval.
From Huma Require Import HumaDutPipelineWriteEpoch HumaDutStqFastTypeQBHeldFeedback.
From Huma Require Import HumaDutPipelineWriteRsPins.
Import PipelineWriteRsPins.
From Huma Require Import HumaDutPipelineWriteRsMux.
From Huma Require Import HumaDutPipelineLoadRawPins HumaDutPipelineLoadWordPins HumaDutLdOwnerRead.
Import PipelineWriteRsMux PipelineLoadRawPins.
Module PipelineLoadSelect.
Local Opaque raw pin port.
Section Select.
Variables (d st:State) (q:Z).
Hypotheses (H:observed d st) (Q:0<=q<64).
Lemma back i:(14<=i<18)%nat -> word st (id (hit q i))=1 ->
 word st (id (ep q i))=word st (LdOwnerRead.ff q 3) ->
 exists l,(14<=l<=i)%nat /\ response st q l /\
 word st (id (raw q i))=word st (id (port l)) /\
 flag st (id (gate q l))=true /\ (forall p,(l<p<=i)%nat -> flag st (id (gate q p))=false).
Proof.
 induction i as [|i IH];[lia|]. intros I V E.
 pose proof (proj2 (proj2 (verified _ Q))) as R. destruct (R _ I) as [T [G _]].
 rewrite (sample _ _ _ H Q (S i) ep 4 (tap_expr 4 (stamp (S i))) _ I ltac:(lia)
   (good_tap _ _ H 4 _ ltac:(lia) (proj1 (proj2 (ports _ I))))
   ltac:(intros m M;exact (width_of _ _ _ (proj1 (R m M)))) T) in E.
 rewrite (sample _ _ _ H Q (S i) hit 1 (RV.lit 1 1) 1 I ltac:(lia) ltac:(split;[lia|reflexivity])
   ltac:(intros m M;exact (width_of _ _ _ (proj1 (proj2 (R m M))))) G) in V.
 pose proof (proj2 (wires q Q)) as W.
 rewrite (sample _ _ _ H Q (S i) raw 32 (op (port (S i))) _ I ltac:(lia)
   (PhysicalPc.get _ _ H _ _ _ _ (width _ I))
   ltac:(intros m M;exact (width_of _ _ _ (W m M))) (W _ I)).
 destruct (flag st (id (gate q (S i)))) eqn:F.
 - exists (S i). split;[lia|split;[exact (recover _ _ _ H Q _ I F E)|split;[reflexivity|split;[exact F|intros;lia]]]].
 - destruct (Nat.eqb_spec (S i) 14);[discriminate V|].
   replace (S i-1)%nat with i in V,E |- * by lia.
   destruct (IH ltac:(lia) V E) as (l&B&A&Y&Z0&Z). exists l. split;[lia|]. split;[exact A|].
   split;[exact Y|]. split;[exact Z0|]. intros p P. destruct (Nat.eq_dec p (S i)) as [->|D];[exact F|apply Z;lia].
Qed.
End Select.
Definition selected st q i:=PipelineWriteRsMux.response st q i /\
 flag st (id (gate q i))=true /\ (forall p,(i<p<18)%nat -> flag st (id (gate q p))=false).
Local Opaque NpcDeepLdWires.wires.
Lemma match_slot d st q:observed d st -> 0<=q<64 -> PipelineWriteDc.returned st q=true ->
 exists l,(14<=l<18)%nat /\ selected st q l /\
 word st (id (PipelineLoadWordPins.y (PipelineLoadWordPins.row q)))=word st (id (port l)).
Proof.
 intros H Q E. unfold PipelineWriteDc.returned in E. rewrite (proj2 (PipelineWriteDc.linked_q _ Q)) in E.
 pose proof (NpcDeepLdWires.verified _ Q) as V. unfold NpcDeepLdWires.check in V.
 set (p:=NpcDeepLdWires.wires q) in *.
 destruct (andb_prop _ _ V) as [A _]. destruct (andb_prop _ _ A) as [_ B].
 destruct (andb_prop _ _ B) as [_ C]. destruct (andb_prop _ _ C) as [_ D].
 destruct (andb_prop _ _ D) as [F G]. destruct (andb_prop _ _ F) as [X Y].
 destruct (andb_prop _ _ G) as [Z U]. destruct (andb_prop _ _ U) as [R _].
 unfold wiretest in X,Z. apply drive_ok in X,Z.
 destruct (StqFastTypeQBHeldFeedback.high _ _ H _ _ _ Z (width_of _ _ _ X) (width_ok _ _ _ R) E) as [L M].
 unfold flag in L. apply Z.eqb_eq in L.
 destruct (PipelineWriteRsPins.verified _ Q) as (J&T&W).
 destruct (PipelineWriteEpoch.verified _ Q) as (X0&X1&_).
 pose proof (ExLoadAgSelect.equal _ _ H
  (let l:=p 44%nat in Stq.Pin (id l) (ReadZero.page l) (idx l)) 4
  (op (PipelineWriteEpoch.addr q)) (op (ep q 17)) _ _ J
  (PhysicalPc.get _ _ H _ _ _ _ X1) (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ (proj1 (W 17%nat ltac:(lia)))))) as Match.
 cbn [Stq.id] in Match. rewrite (ReadRoute.bit_value _ _ _ _ Match),Z.eqb_eq,X0 in M.
 assert (S:word st (id (hit q 17))=1).
 { rewrite T. destruct (andb_prop _ _ V) as [A0 _].
   destruct (andb_prop _ _ A0) as [_ A1]. destruct (andb_prop _ _ A1) as [_ A2].
   destruct (andb_prop _ _ A2) as [A3 _]. destruct (andb_prop _ _ A3) as [_ A4].
   destruct (andb_prop _ _ A4) as [A5 A6]. unfold NpcDeepLdEval.test in A6. apply drive_ok in A6.
   destruct (StqFastTypeQBHeldFeedback.high _ _ H _ _ _ X (width_ok _ _ _ Y) (width_of _ _ _ A6)
     (proj2 (Z.eqb_eq _ _) L)) as [P _]. exact (proj1 (Z.eqb_eq _ _) P). }
 destruct (back _ _ _ H Q 17%nat ltac:(lia) S (eq_sym M)) as (l&I&O&Raw&On&Last).
 exists l. split;[lia|]. split;[split;[exact O|split;[exact On|intros;apply Last;lia]]|].
 rewrite <- (proj1 (wires _ Q)). exact Raw.
Qed.
Lemma unique st q i j:(14<=i<18 /\ 14<=j<18)%nat -> selected st q i -> selected st q j -> i=j.
Proof.
 intros T [_ [A B]] [_ [C D]].
 destruct (Nat.lt_trichotomy i j) as [I|[I|I]];[rewrite (B j ltac:(lia)) in C|exact I|rewrite (D i ltac:(lia)) in A];discriminate.
Qed.
End PipelineLoadSelect.
