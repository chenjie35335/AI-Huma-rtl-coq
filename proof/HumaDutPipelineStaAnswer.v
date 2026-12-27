From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutSelect.
Import Frame NativeStore Select.

From Huma Require Import HumaDutLoadCore.

From Huma Require Import HumaDutStq.
Import Stq.

From Huma Require Import HumaDutStqUpdate HumaDutStqWrite.
Import StqUpdate StqWrite.
From Huma Require Import HumaDutStqStaTrRows.
Import StqStaTrRows LoadLogic.
From Huma Require Import HumaDutWbRobMask HumaDutStqFastTypeQBPayloadPins HumaDutStqFastTypeQPendingCheck HumaDutStqFastTypeQBPayloadFault HumaDutStqStaTrMux.
From Huma Require Import HumaDutGuard.
From Huma Require Import HumaDutTrace HumaDutStqStaBare HumaDutStqStaResult HumaDutStqStaMode
 HumaDutReadRoute HumaDutStqFastTypeQBSingleMiss HumaDutBus HumaDutLoadAddress.
From Huma Require Import HumaDutNpcDeepStaTlbPeek HumaDutNpcDeepStaTlbOwner HumaDutNpcDeepStaTlbCompete
 HumaDutNpcDeepStaTlbPins HumaDutStqFastTypeQBTarget HumaDutStqFastTypeQIdentity HumaDutCsrIrq HumaDutReadZero.
Module PipelineStaAnswer.
Import Bus StqFastTypeQBPayloadFault StqFastTypeQBPayloadPins.
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation G := (good d st).
Lemma pf r:well r -> (cut (StqStaTrMux.packed st r) 33 1=?1)=flag_of st (StqStaTrRows.fault r).
Proof.
 intro Well.
 unfold StqStaTrMux.packed. rewrite cut_split by lia. cbn [Z.ltb Z.compare Pos.compare Pos.compare_cont].
 rewrite cut_split by lia. cbn [Z.ltb]. rewrite cut_zero by lia.

 destruct (full _ _ H _ 1 ltac:(lia) (proj1 (proj2 Well))) as [L _].
 change (0<=word st (id (StqStaTrRows.fault r))<2) in L. change ((word st (id (StqStaTrRows.fault r)) mod 2=?1)=flag_of st (StqStaTrRows.fault r)). rewrite (Z.mod_small _ _ L). reflexivity.
Qed.
Import StqStaTrMux.
Local Opaque StqUpdate.all tab port_at gates.
Lemma answer q:0<=q<64 -> miss st q=match StqStaTrMux.pick st q with
 |Some r=>flag_of st (StqStaTrRows.fault r)
 |None=>false end.
Proof.
 intros Q. set (u:=port_at q). set (t:=gates q).
  destruct (StqStaTrRows.valid _ Q) as (X & Y & Z & K & L & V & P & M & N & R).
  fold t u in X,Y,Z,K,L,V,P,M,N,R.
  pose proof (StqWrite.flagbit _ _ H _ X) as A.
  pose proof (StqWrite.flagbit _ _ H _ Y) as B.
  pose proof (StqWrite.flagbit _ _ H _ Z) as C.
  destruct StqStaTrRows.ok as [S0 [S1 S2]].
  assert (O : G 35 (RV.lit 35 0) 0) by (split;[lia|reflexivity]).
  pose proof (mux _ _ H _ _ _ _ _ _ _ _ _ _ P ltac:(lia) A (read_reply _ _ H _ S0) O) as W0.
  pose proof (mux _ _ H _ _ _ _ _ _ _ _ _ _ M ltac:(lia) B (read_reply _ _ H _ S1) W0) as W1.
  pose proof (mux _ _ H _ _ _ _ _ _ _ _ _ _ N ltac:(lia) C (read_reply _ _ H _ S2) W1) as W2.
  pose proof (result _ _ H _ _ _ _ N (proj2 W2)) as D0.
  assert (O1:G 1 (RV.lit 1 0) 0) by (split;[lia|reflexivity]).
  assert (T:G 1 (RV.lit 1 1) 1) by (split;[lia|reflexivity]).
  pose proof (mux _ _ H _ _ _ _ _ _ _ _ _ _ K ltac:(lia) A T O1) as V0.
  pose proof (mux _ _ H _ _ _ _ _ _ _ _ _ _ L ltac:(lia) B T V0) as V1.
  pose proof (mux _ _ H _ _ _ _ _ _ _ _ _ _ V ltac:(lia) C T V1) as V2.
  destruct (StqUpdate.valid _ Q) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & P35 & _).
  assert (J:G 1 (ref (v2 t)) (Z.b2z (flag_of st (h2 t) || flag_of st (h1 t) || flag_of st (h0 t)))).
  { destruct (flag_of st (h2 t)),(flag_of st (h1 t)),(flag_of st (h0 t));exact V2. }

 unfold miss. rewrite (StqFastTypeQBSingleMiss.enabled _ _ H _ _ _ _ (StqFastTypeQBSingleMiss.pin _ Q) P35 J).
 unfold grab,StqStaTrMux.pick. fold u t. rewrite D0.
 destruct (flag_of st (h2 t)),(flag_of st (h1 t)),(flag_of st (h0 t));cbn [orb andb];
   try rewrite (pf _ S0);try rewrite (pf _ S1);try rewrite (pf _ S2);reflexivity.
Qed.
Definition outcome (i:nat):=nth i [r0;r1;r2] r0.
Lemma selected q i : (i<3)%nat ->
 (forall l,(l<3)%nat -> NpcDeepStaTlbCompete.match_row st q l=true <-> i=l) ->
 StqStaTrMux.pick st q=Some (outcome i).
Proof.
 intros I E. unfold StqStaTrMux.pick.
 pose proof (E O ltac:(lia)) as A. pose proof (E 1%nat ltac:(lia)) as B. pose proof (E 2%nat ltac:(lia)) as C.
 change (flag_of st (h0 (gates q))=true <-> i=0%nat) in A.
 change (flag_of st (h1 (gates q))=true <-> i=1%nat) in B.
 change (flag_of st (h2 (gates q))=true <-> i=2%nat) in C.
 destruct (flag_of st (h0 (gates q))), (flag_of st (h1 (gates q))), (flag_of st (h2 (gates q)));
   destruct i as [|[|[|i]]];try lia;try reflexivity;intuition discriminate.
Qed.
Lemma answered q i : 0<=q<64 -> (i<3)%nat -> NpcDeepStaTlbCompete.request st i ->
 StqStaTrMux.pick st q=Some (outcome i) -> miss st q=true \/ reply st q=true.
Proof.
 intros Q I V P.
 assert (T:ReadZero.atwidth (NpcDeepStaTlbOwner.ok i) 1 /\ ReadZero.atwidth (NpcDeepStaTlbOwner.fault i) 1).
 { destruct StqStaTrRows.ok as [(A&B&_) [(C&D&_) (E&F&_)]].
   destruct i as [|[|[|i]]];[exact (conj A B)|exact (conj C D)|exact (conj E F)|lia]. }
 pose proof (ReadRoute.bit_value _ _ _ _ (CsrIrq.lor _ _ H _ _ _ _ _ _ _
   (NpcDeepStaTlbOwner.connected _ I) (tap_bit _ _ H _ _ _ (proj1 T)) (tap_bit _ _ H _ _ _ (proj2 T)))) as G.
 unfold NpcDeepStaTlbCompete.request in V. rewrite G,orb_true_iff in V.
 destruct V as [M|M].
 - right. pose proof (exec _ _ H q Q) as X. unfold translated in X. rewrite P in X.
   assert (Z:flag_of st (success (outcome i))=true)
     by (destruct i as [|[|[|i]]];[exact M|exact M|exact M|lia]).
   rewrite Z in X. unfold reply. destruct (flag_of st (response (port_at q)));[reflexivity|discriminate].
 - left. rewrite (answer q Q),P. destruct i as [|[|[|i]]];[exact M|exact M|exact M|lia].
Qed.
End Run.
End PipelineStaAnswer.
