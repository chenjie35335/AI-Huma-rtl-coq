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
From Huma Require Import HumaDutLoadCore.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutReadRoute.

From Huma Require Import HumaDutArbKill.

From Huma Require Import HumaDutArbKill.

From Huma Require Import HumaDutReadRoute.

From Huma Require Import HumaDutNpcDeepMaskBase HumaDutTrace HumaDutEdge HumaDutPc HumaDutBus
 HumaDutReadRoute.
Import LoadLogic Bus ReadZero.

From Huma Require Import HumaDutPipelineCarryMask HumaDutPipelineWakeYoung
 HumaDutNpcDeepLdIqAluResident HumaDutStqFastTypeQPlain HumaDutStqFastTypeQBHeldDest
 HumaDutStqFastTypeQBWakeStart HumaDutWbRobCommit HumaDutPipelineCoverage HumaDutPipelineJoint.
From Huma Require Import HumaDutPipelineWakeAluPins HumaDutStqFastTypeQBWakePlans
 HumaDutStqFastTypeQBWakeEmit HumaDutStqFastTypeQBWakeBroadcast HumaDutStqFastTypeQBWakeAlu
 HumaDutCsrPathIqPairUnique HumaDutCsrPathIqPairSource HumaDutRobDoneSurvivor HumaDutCsrPathRowIssue
 HumaDutStqFastTypeQBHeldEnable HumaDutStqFastTypeQBWakeClass HumaDutRobDoneOrigin
 HumaDutStateNextLocal HumaDutStqFastTypeQBKeep HumaDutNpcDeepLifeWindow HumaDutGuard
 HumaDutStqWrite HumaDutGprIqLayout.
From Huma Require Import HumaDutStqFastTypeQBWakeCsr HumaDutCsrNormalIssue HumaDutCsrNormalSlotMux HumaDutCsrNormalSlotHistory HumaDutCsrNormalSlotFields HumaDutStqFastTypeQBClear HumaDutStqFastTypeQBHeldClass HumaDutPrfEdge HumaDutPipelineWakeCsrMask.
Module PipelineWakeAluSafe.
Import StqFastTypeQBWakePlans StqFastTypeQBWakeBroadcast.
Lemma paths u:(u<6)%nat -> id (uop_ u)=GprIqLayout.arg u.
Proof. intro U. destruct u as [|[|[|[|[|[|u]]]]]];try reflexivity;lia. Qed.
Theorem permitted init env s k n u v :
 DutTrace.legal init env s (S(S k)) -> StqFastTypeQPlain.no_atomic s (S(S k)) ->
 (0<k)%nat -> (u<6)%nat ->
 flag (fst(s k)) (id (ack u))=true ->
 pick (fst(s k)) 7 (tag (lane (8+u)))=v ->
 StqFastTypeQBWakeStart.owner s (S k) v n ->
 DutTrace.signal (env (S k)) reset_n_id 1 1 -> flag (fst(s(S k))) 89879=false ->
 StateNextLocal.in_window (fst(s(S(S k)))) n ->
 (if Z.eq_dec (StqFastTypeQBWakeClass.category (fst(s k)) u) 6
  then StqFastTypeQBWakeCsr.guard (fst(s(S k)))
  else StqFastTypeQBHeldEnable.permitted (fst(s(S k))) (StqFastTypeQBWakePlans.port u)).
Proof.
 intros L N K0 U A Eq [[Res Eq0] _] R Cl W.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (DutEdge.previous _ _ _ _ P) as K.
 pose proof (CsrPathIqPairSource.active env s (S k) n Res) as D.
 destruct (RobOrigin.back _ _ _ _ _ P (proj1 D)) as [Pr _].
 pose proof (WbRobCommit.running _ _ _ _ K Pr) as Run.
 destruct (Frame.at_edge _ _ _ _ K) as [e H0].
 pose proof (StqFastTypeQBWakeEmit.launch _ _ _ H0 U A) as E.
 set (z:=Z.to_nat (CsrPathRowIssue.tag (fst(s k)) u)).
 assert (X:(z<128)%nat /\ CsrPathRowIssue.tag (fst(s k)) u=Z.of_nat z).
 { pose proof (bitSlice_bounds 19 26 (word (fst(s k)) (GprIqLayout.arg u))) as T.
   change (0<=CsrPathRowIssue.tag (fst(s k)) u<128) in T. unfold z. lia. }
 destruct X as [M X].
 assert (Y:forall j,(k<=j<S k)%nat -> flag (fst(s j)) PhysicalGuard.running=true)
   by (intros j J;replace j with k by lia;exact Run).
 pose proof (proj2 (PipelineCoverage.combined _ _ _ _ P (PipelineJoint.plain _ _ (S k) N ltac:(lia)))) as C.
 destruct (Frame.at_edge _ _ _ _ P) as [d F].
 pose proof (proj1 (PhysicalPc.get _ _ F 236989 5 849 1017 ltac:(vm_compute;auto))) as Bound.
 assert (Safe:NpcDeepLdIqAluResident.origin s (S k) z u k -> flag (fst(s(S k))) 236994=true ->
   Z.testbit (StqWrite.cut (word (fst(s k)) (GprIqLayout.arg u)) 38 32) (word (fst(s(S k))) 236989)=true ->
   StqFastTypeQBClear.cleared (fst(s k)) (word (fst(s(S k))) 236989)=true).
 { intros Origin B Dep.
 destruct (NpcDeepLdIqAluResident.resident _ _ _ _ z u k P C M U
   Origin
   ltac:(split;[lia|exact (conj E (conj X Y))]) (StqFastTypeQBKeep.power _ R)) as [Em [Active Pend]].
 pose proof (StqFastTypeQBHeldDest.owner _ _ _ _ _ _ _ P M Em Y) as Tag.
 rewrite (proj1 (proj2 (spec _ U))) in Eq.
 change (StqWrite.cut (word (fst(s k)) (id (uop_ u))) 158 7=v) in Eq.
 rewrite (paths _ U) in Eq. unfold StqFastTypeQBHeldDest.dest in Tag. rewrite Eq in Tag.
 pose proof (CsrPathIqPairUnique.unique init env s (S(S k)) (S k) n L N ltac:(lia)
  (StqFastTypeQBKeep.power _ R) D z Active (eq_trans Tag (eq_sym Eq0))) as Z0.
 clearbody z. subst z.
 destruct Em as (_&_&_&_&Fr&Un).
 pose proof (NpcDeepLifeWindow.occupied _ _ _ _ _ L ltac:(lia) (proj2 (proj1 D)) M) as Hold.
 destruct (PipelineWakeYoung.excluded init env s k (S k) n u L N ltac:(lia) M U E X Fr
    ltac:(intros j J;destruct (Nat.eq_dec j (S k)) as [->|];[exact Hold|apply Un;lia])
    (conj M (proj1 (RobSurvivor.member _ _ M) W)) B Dep) as (j&J&H).
 replace j with k in H by lia. exact H. }
 destruct (Z.eq_dec (StqFastTypeQBWakeClass.category (fst(s k)) u) 6) as [Cat|Cat];split;try exact Cl;intro B.
 - destruct (StqFastTypeQBWakeAlu.classify _ _ _ H0 U A) as [A0|[Z _]].
   { change (StqFastTypeQBHeldClass.lane_bit 81794 (StqFastTypeQBWakeClass.category (fst(s k)) u)=1) in A0.
     rewrite Cat in A0. discriminate. }
   subst u.
   assert (Load:CsrNormalSlotMux.load (fst(s k))=true).
   { rewrite (CsrNormalIssue.accepted _ _ H0). unfold CsrNormalIssue.handshake.
     change (flag (fst(s k)) 52775=true) in E. change (CsrNormalSlotFields.incoming (fst(s k)) 0 5=6) in Cat.
     rewrite E,Cat. reflexivity. }
   pose proof (PrfEdge.running _ _ _ _ P Pr) as Timing.
   specialize (Safe ltac:(right;split;[reflexivity|];split;[exact (StqFastTypeQBWakeCsr.capture _ _ Timing Load)|];split;[exact Load|cbn [CsrNormalSlotHistory.last_load];rewrite Load;reflexivity]) B).
   pose proof (ArbKill.conflict _ _ F (Tap 236675 32 None 849 703) (ReadZero.L 52762 59 114) (ReadZero.L 52763 100 106)
    ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)) as Pin.
 pose proof (ReadRoute.bit_value _ _ _ _ Pin) as Gate. cbn [id] in Gate. rewrite Gate,
    negb_false_iff,Z.eqb_eq,(NpcDeepMaskBase.decode _ _ F).
 apply Z.bits_inj. intro h. rewrite Z.land_spec,Z.bits_0.
 destruct (Z.eq_dec h (word (fst(s(S k))) 236989)) as [->|D0].
 2:{ rewrite Z.pow2_bits_false by lia. apply andb_false_r. }
 apply not_true_iff_false. rewrite andb_true_iff. intros [Hit _].
 change (Z.testbit (word (fst(s(S k))) 236675) (word (fst(s(S k))) 236989)=true) in Hit.
 rewrite (PipelineWakeCsrMask.sampled _ _ _ Timing Load Bound),andb_true_iff,negb_true_iff in Hit.
 destruct Hit as [Dep Clear]. rewrite (Safe Dep) in Clear. discriminate.
 - pose proof (StqFastTypeQBWakeAlu.issue _ _ _ H0 U A Cat) as G.
 destruct (PipelineWakeAluPins.pins _ U) as (a&f&t&x&m&b&W0).
 pose proof W0 as (_&_&Fire&_&_&_&_&[W1 [W2 W3]]).
 rewrite Fire in G.
 rewrite (ReadRoute.bit_value _ _ _ _ (ArbKill.conflict _ _ F _ _ _ W1 W2 W3)),
    negb_false_iff,Z.eqb_eq,(NpcDeepMaskBase.decode _ _ F).
 apply Z.bits_inj. intro h. rewrite Z.land_spec,Z.bits_0.
 destruct (Z.eq_dec h (word (fst(s(S k))) 236989)) as [->|D0].
 2:{ rewrite Z.pow2_bits_false by lia. apply andb_false_r. }
 apply not_true_iff_false. rewrite andb_true_iff. intros [Hit _].
 destruct (PipelineCarryMask.rewind init env s k (S k) u _ _ _ _ _ _ _ _ P ltac:(lia) W0 G
   ltac:(intros;exfalso;lia) Y Bound Hit) as [Dep Clear].
 specialize (Safe ltac:(left;split;[lia|];split;[exact E|];split;[exact X|];split;[exact G|];split;[intros;exfalso;lia|exact Y]) B Dep).
 rewrite (Clear k ltac:(lia)) in Safe. discriminate.
Qed.
End PipelineWakeAluSafe.
