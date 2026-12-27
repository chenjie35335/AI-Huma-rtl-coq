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

From Huma Require Import HumaDutNpcDeepLdIqLsuPairs.

From Huma Require Import HumaDutPipelineWritePriority.
From Huma Require Import HumaDutPipelineWriteWinner HumaDutPipelineOverlap HumaDutPipelineWriteDc
 HumaDutNpcDeepLdWires HumaDutNpcDeepLdEval HumaDutNpcBankCheck HumaDutLdOwnerRead.
Import NpcDeepLdIqLsuPairs PipelineWritePriority NpcBankCheck NpcDeepLdEval.
From Huma Require Import HumaDutPipelineWriteEpoch HumaDutPipelineWriteSelect HumaDutPipelineWriteState HumaDutNpcDeepLdKeep.
Module PipelineSyncPl12Select.
Import PipelineWriteWinner PipelineWriteEpoch.
Definition epoch st i:=word st (id (tag i)).
Local Opaque PipelineWritePriority.tap NpcDeepLdWires.wires PipelineOverlap.lane.
Lemma match_request d st q i:observed d st -> 0<=q<64 -> (14<=i<18)%nat ->
 valid st i=true -> address st i=q -> ~duplicate st i ->
 epoch st i=word st (LdOwnerRead.ff q 3) ->
 code st i=1 -> NpcDeepLdKeep.state st q=2 ->
 flag st (id (PipelineOverlap.lane q 0%nat))=true /\ PipelineOverlap.code st (PipelineOverlap.lane q 17%nat)=1.
Proof.
 intros H Q I G A N E W X.
 destruct (PipelineWriteSelect.through _ _ _ H Q i 17%nat ltac:(lia) G A N) as [Y [R S]].
 destruct (PipelineWriteEpoch.verified _ Q) as (B&D&F&U&K).
 pose proof (proj1 (PipelineWritePriority.wires _ 17%nat Q ltac:(lia))) as Z.
 split.
 2: { unfold action in S. rewrite Z,W in S. exact S. }
 destruct (K 17%nat ltac:(lia)) as [M _].
 pose proof (ExLoadAgSelect.equal _ _ H
   (let l:=NpcDeepLdWires.wires q 42%nat in Stq.Pin (id l) (ReadZero.page l) (idx l))
   4 (op (addr q)) (op (ep q 17)) _ _ F (PhysicalPc.get _ _ H _ _ _ _ D)
   (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ M))) as Match.
 cbn [Stq.id] in Match. unfold epoch in E. rewrite R,E,B,Z.eqb_refl in Match.
 rewrite U in Y.
 pose proof (NpcDeepLdWires.verified _ Q) as V. unfold NpcDeepLdWires.check in V. set (p:=NpcDeepLdWires.wires q) in *.
 destruct (andb_prop _ _ V) as [Va Vb]. clear V.
 destruct (andb_prop _ _ Va) as [Vaa Vab]. clear Va.
 destruct (andb_prop _ _ Vaa) as [Vaaa Vaab]. clear Vaa.
 destruct (andb_prop _ _ Vaaa) as [Vaaaa Vaaab]. clear Vaaa.
 destruct (andb_prop _ _ Vaaaa) as [Vaaaaa Vaaaab]. clear Vaaaa.
 destruct (andb_prop _ _ Vaaaaa) as [C1 C2]. clear Vaaaaa.
 destruct (andb_prop _ _ Vaaaab) as [C3 C4]. clear Vaaaab.
 destruct (andb_prop _ _ Vaaab) as [Vaaaba Vaaabb]. clear Vaaab.
 destruct (andb_prop _ _ Vaaaba) as [C5 C6]. clear Vaaaba.
 apply Z.eqb_eq in C6.
 destruct (andb_prop _ _ Vaaabb) as [C7 Vaaabbb]. clear Vaaabb.
 apply Z.eqb_eq in C7.
 destruct (andb_prop _ _ Vaaabbb) as [C8 C9]. clear Vaaabbb.
 apply Z.eqb_eq in C8.
 apply Z.eqb_eq in C9.
 destruct (andb_prop _ _ Vaab) as [Vaaba Vaabb]. clear Vaab.
 destruct (andb_prop _ _ Vaaba) as [Vaabaa Vaabab]. clear Vaaba.
 destruct (andb_prop _ _ Vaabaa) as [C10 C11]. clear Vaabaa.
 apply Z.eqb_eq in C10.
 apply Z.eqb_eq in C11.
 destruct (andb_prop _ _ Vaabab) as [C12 C13]. clear Vaabab.
 destruct (andb_prop _ _ Vaabb) as [Vaabba Vaabbb]. clear Vaabb.
 destruct (andb_prop _ _ Vaabba) as [C14 C15]. clear Vaabba.
 destruct (andb_prop _ _ Vaabbb) as [C16 Vaabbbb]. clear Vaabbb.
 destruct (andb_prop _ _ Vaabbbb) as [C17 C18]. clear Vaabbbb.
 destruct (andb_prop _ _ Vab) as [Vaba Vabb]. clear Vab.
 destruct (andb_prop _ _ Vaba) as [Vabaa Vabab]. clear Vaba.
 destruct (andb_prop _ _ Vabaa) as [Vabaaa Vabaab]. clear Vabaa.
 destruct (andb_prop _ _ Vabaaa) as [C19 C20]. clear Vabaaa.
 destruct (andb_prop _ _ Vabaab) as [C21 C22]. clear Vabaab.
 destruct (andb_prop _ _ Vabab) as [Vababa Vababb]. clear Vabab.
 destruct (andb_prop _ _ Vababa) as [C23 C24]. clear Vababa.
 destruct (andb_prop _ _ Vababb) as [C25 Vababbb]. clear Vababb.
 destruct (andb_prop _ _ Vababbb) as [C26 C27]. clear Vababbb.

 pose proof (status d st H (p 41%nat) 2 (width_ok _ _ _ C1) ltac:(rewrite C6;exact X)) as S0.
 pose proof (PipelineWriteState.unequal d st H _ _ _ 8 2 C20 ltac:(lia) ltac:(lia) S0) as T1.
 pose proof (andr d st H _ _ _ _ C21 C22 T1) as T2.
 pose proof (literal d st H _ _ _ 6 _ _ C23 ltac:(lia) T2 S0) as S1.
 unfold NpcDeepLdEval.test in C24. unfold wiretest in C25,C27.
 pose proof (ExLoadAgSelect.equal _ _ H
    (let l:=p 36%nat in Stq.Pin (id l) (ReadZero.page l) (idx l)) 4 _ _ _ 2
    (drive_ok _ _ _ _ C24) S1 ltac:(split;[lia|reflexivity])) as T3.
 pose proof (tap_bit _ _ H _ _ _ (width_ok _ _ _ C26)) as T4.
 unfold flag in T4. fold p in Y. rewrite Y in T4.
 pose proof (logical _ _ H _ _ _ true true (drive_ok _ _ _ _ C25) T4 T3) as T5.
 pose proof (logical _ _ H _ _ _ true true (drive_ok _ _ _ _ C27) T5 Match) as T6.
 assert (Link:forallb (fun n=>id (PipelineOverlap.lane (Z.of_nat n) 0%nat)=?id (NpcDeepLdWires.wires (Z.of_nat n) 33%nat)) (seq 0 64)=true)
   by (vm_compute;reflexivity).
 rewrite forallb_forall in Link. specialize (Link (Z.to_nat q) ltac:(apply in_seq;lia)).
 rewrite Z2Nat.id,Z.eqb_eq in Link by lia. rewrite Link. exact (ReadRoute.bit_value _ _ _ _ T6).
Qed.
End PipelineSyncPl12Select.

