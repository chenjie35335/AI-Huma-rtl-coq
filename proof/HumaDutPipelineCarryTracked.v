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

From Huma Require Import HumaDutExAluEnable.
From Huma Require Import HumaDutArbKill.

From Huma Require Import HumaDutReadRoute.

From Huma Require Import HumaDutStqFastTypeQBHeldBefore HumaDutNpcDeepLdIqAluFeed
 HumaDutNpcDeepMaskBase HumaDutStqFastTypeQBFwdRoute HumaDutStqFastGate HumaDutTrace HumaDutEdge
 HumaDutWbRobRetained HumaDutStqDataMerge HumaDutPc HumaDutBus HumaDutReadRoute.
Import LoadLogic Bus ReadZero WbRobRetained NpcDeepLdIqAluFeed StqFastGate StqFastTypeQBFwdRoute.

From Huma Require Import HumaDutPipelineCarryMask HumaDutPipelineWakeYoung HumaDutNpcDeepLdIqAluResident
 HumaDutStqFastTypeQPlain HumaDutStqFastTypeQBHeldDest HumaDutStqFastTypeQBWakeStart HumaDutWbRobCommit
 HumaDutRobDoneRecovery HumaDutPipelineCoverage HumaDutPipelineJoint
 HumaDutNpcDeepLdIqAgLock.
Module PipelineCarryTracked.
Definition saves (s:nat->IFF) j v:=forall n, StqFastTypeQBWakeStart.owner s j v n ->
 flag (fst(s(S j))) 236994=true ->
 unallocated s j (S(S j)) n /\ RobRecover.resident (fst(s(S(S j)))) n.
Lemma lane init env s j v u :
 DutTrace.legal init env s (S(S j)) -> StqFastTypeQPlain.no_atomic s (S(S j)) ->
 (0<j)%nat -> DutTrace.signal (env j) reset_n_id 1 1 -> v<>0 ->
 saves s j v -> (u<4)%nat ->
 StqDataMerge.hit (fst(s j)) v (feed (line u))=true -> ~priority (fst(s j)) (line u) ->
 flag (fst(s(S j))) 236994=true ->
 flag (fst(s(S j))) (id (ExAluEnable.overlap (PipelineCarryMask.port u)))=false.
Proof.
 intros L N J R NZ S0 U H V B.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (DutEdge.previous _ _ _ _ P) as K.
 pose proof (WbRobCommit.running _ _ _ _ K R) as Run.
 destruct (NpcDeepLdIqAluFeed.prior _ _ _ j u v K J ltac:(lia) H) as (k&n&M&A&D).
 pose proof A as (T&E&X&G&Y&Z).
 pose proof (proj2 (PipelineCoverage.combined _ _ _ _ K (PipelineJoint.plain _ _ j N ltac:(lia)))) as C.
 destruct (NpcDeepLdIqAluResident.resident _ _ _ _ _ u k K C M ltac:(lia) (or_introl A)
   (conj T (conj E (conj X Z))) (StqFastTypeQBHeldBefore.power _ _ _ _ K Run)) as [Em [Active Pend]].
 pose proof (StqFastTypeQBHeldDest.owner _ _ _ _ _ _ _ K M Em Z) as Tag. rewrite D in Tag.
 destruct (S0 n (conj (conj (conj Active (fun eq=>NZ (eq_trans (eq_sym Tag) eq))) Tag) Pend) B) as [Keep Live].
 destruct Em as (_&_&_&_&Fr&Un).
 destruct (PipelineCarryMask.pins _ U) as (a&f&t&x&m&b&W).
 destruct (Frame.at_edge _ _ _ _ P) as [d F].
 pose proof W as (_&_&_&_&_&_&_&[W0 [W1 W2]]).
 rewrite (ReadRoute.bit_value _ _ _ _ (ArbKill.conflict _ _ F _ _ _ W0 W1 W2)),
    negb_false_iff,Z.eqb_eq,(NpcDeepMaskBase.decode _ _ F).
 pose proof (proj1 (PhysicalPc.get _ _ F 236989 5 849 1017 ltac:(vm_compute;auto))) as Bound.
 apply Z.bits_inj. intro h. rewrite Z.land_spec,Z.bits_0.
 destruct (Z.eq_dec h (word (fst(s(S j))) 236989)) as [->|D0].
 2:{ rewrite Z.pow2_bits_false by lia. apply andb_false_r. }
 apply not_true_iff_false. rewrite andb_true_iff. intros [Hit _].
 destruct (Frame.at_edge _ _ _ _ K) as [e H0].
 destruct (PipelineCarryMask.rewind init env s k (S j) u _ _ _ _ _ _ _ _ P ltac:(lia) W G
    ltac:(intros p I;destruct (Nat.eq_dec p j) as [->|];[exact (PipelineCarryMask.pause _ _ _ _ H0 U H V)|exact (proj1 (Y p ltac:(lia)))])
    ltac:(intros p I;destruct (Nat.eq_dec p j) as [->|];[exact Run|apply Z;lia]) Bound Hit) as [Dep Clear].
 destruct (PipelineWakeYoung.excluded init env s k (S j) n u L N ltac:(lia) M ltac:(lia) E X Fr
    ltac:(intros p I;destruct (lt_dec p j);[apply Un|apply Keep];lia) Live B Dep) as (p&I&Q).
 rewrite (Clear p I) in Q. discriminate.
Qed.
Theorem hold init env s j v :
 DutTrace.legal init env s (S(S j)) -> StqFastTypeQPlain.no_atomic s (S(S j)) ->
 (0<j)%nat -> DutTrace.signal (env j) reset_n_id 1 1 -> v<>0 ->
 saves s j v -> NpcDeepLdIqAgLock.hold s j v.
Proof.
 intros L N J R NZ S0 i [-> | [-> | [-> | ->]]];[exact (lane _ _ _ _ _ 3%nat L N J R NZ S0 ltac:(lia))|
 exact (lane _ _ _ _ _ 2%nat L N J R NZ S0 ltac:(lia))|exact (lane _ _ _ _ _ 1%nat L N J R NZ S0 ltac:(lia))|
 exact (lane _ _ _ _ _ O L N J R NZ S0 ltac:(lia))].
Qed.
End PipelineCarryTracked.
