From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutBus HumaDutSlots
  HumaDutSlotsBank0 HumaDutPack HumaDutSelect HumaDutCapture HumaDutCapture0
  HumaDutPc HumaDutDest.
Import Frame NativeStore Bus Capture PhysicalPc.
From Huma Require Import HumaDutNpc HumaDutPriority HumaDutEdge HumaDutEdgeRetire.
Import Npc.
From Huma Require Import HumaDutCsrEvent HumaDutLoadCore.
From Huma Require Import HumaDutNpcFault HumaDutNpcEvent.
Import LoadLogic.
From Huma Require Import HumaDutLoadFetch HumaDutLoadDecode HumaDutLoadHistory
  HumaDutLdClass HumaDutNpcFetch HumaDutReadRoute.
From Huma Require Import HumaDutSeqDecode HumaDutFetchLine.

From Huma Require Import HumaDutSeqFetch HumaDutPclenShared HumaDutMatchSource
 HumaDutMatchFtqRead HumaDutMatchFtqOrigin HumaDutMatchFront HumaDutStq
 HumaDutNpcTrace HumaDutGprOrigin HumaDutGprOriginCert HumaDutGprCommit
 HumaDutGprSplit HumaDutGprTrace HumaDutNoWriteTrace HumaDutNoWrite HumaDutWb
 HumaDutGprAddr HumaDutGprData HumaDutRobFlags HumaDutRetire HumaDutCsrIrq
 HumaDutRobMask HumaDutReadTrace HumaDutStqProtocol HumaDutChecker HumaDutMatchReplay.

From Huma Require Import HumaDutSequential HumaDutGprPermit HumaDutGprOriginLink HumaDutGprOriginMatch.


From Huma Require Import HumaDutGrant HumaDutBankRead HumaDutCsrRead HumaDutLdEnable
 HumaDutModeNext HumaDutModeNextFlush HumaDutModeStep HumaDutTrapAgreement HumaDutTrapCases HumaDutCsrTrace HumaDutCsrRoute HumaDutCsrSlots0 HumaDutCsr HumaDutModePolicy HumaDutCsrNormalMasks HumaDutCsrNormalFinal HumaDutCsrNormalInject HumaDutModeEvent HumaDutCsrAlias HumaDutBankRef HumaDutCsrReadonly HumaDutCsrSlots1 HumaDutCsrCommands HumaDutTransactions HumaDutCsrNormalMisaLink HumaDutCsrNormalPins HumaDutCsrSlots2 HumaDutCsrSlots3 HumaDutCsrSlots4 HumaDutStoreRetirement HumaDutFenceNextEntry HumaDutFenceNextDenied HumaDutFence.
From Huma Require Import HumaDutFenceNextSlot HumaDutNormalBank HumaDutCsrPathExact HumaDutPipelineSeipPassive.
From Huma Require Import HumaDutPipelineFenceCsr HumaDutPipelineWidth HumaDutFenceNextControl
 HumaDutRobDoneGrant HumaDutRobDoneSpan HumaDutWbBase HumaDutSeip HumaDutStqFastTypeQNoA.
From Huma Require Import HumaDutPipelineFenceBank HumaDutPipelineWalk HumaDutFenceNextFetch
 HumaDutWalkNextMode HumaDutFrontRetired HumaDutFrontTranslation HumaDutRefinement
 HumaDutWalkTrace HumaDutFetchValid HumaDutPipelineStable.
From Huma Require Import HumaDutLdStep.
From Huma Require Import HumaDutPipelineFenceDecode.
From Huma Require Import HumaDutPipelineZicsrPorts HumaDutPipelineZicsrAddress
 HumaDutPipelineZicsrNext HumaDutPipelineZicsrRead HumaDutPipelineFenceTop
 HumaDutCsrPathField HumaDutCsrPathRequest HumaDutPipelineSeipKnownBus
 HumaDutPipelineSeipSurvivor HumaDutPipelineTrapEvent HumaDutPipelineTrapFault
 HumaDutPipelineIrqAdmits HumaDutIrqExact HumaDutModeNextCause HumaDutFenceNextDenied.
From Huma Require Import HumaDutPipelineZicsrRegisters.
From Huma Require Import HumaDutPipelineZicsrGate HumaDutPipelineZicsrLegal
 HumaDutPipelineCsrEcall HumaDutCsrPathPermit HumaDutCsrPathAccess HumaDutCsrPathDenied
 HumaDutPipelineFetchReport HumaDutModeTrace HumaDutFaultFetch HumaDutFaultVector
 HumaDutFenceFaultMemory HumaDutFenceFaultBranch HumaDutPipelineZicsrTop.
From Huma Require Import HumaDutTrapLogic.
From Huma Require Import HumaDutPipelineTrapFence HumaDutFenceNextFetch
 HumaDutFenceNextDenied HumaDutPipelineZicsrPermit HumaDutPipelineFenceDecode.
From Huma Require Import HumaDutCsrNormalStep HumaDutModeNextFault HumaDutFaultLegal.
From Huma Require Import HumaDutPipelineOperandDecode HumaDutRdDecode HumaDutPtwNextQuery
 HumaDutPipelineBranch HumaDutPipelineRegular HumaDutGprPositiveLookup HumaDutNpcDeepRaw
 HumaDutNpcDeepRob HumaDutNpcDeepVector HumaDutPipelineSystemGates HumaDutPipelineFenceDomain
 HumaDutCsrPathRequest HumaDutPipelineZicsrPermit HumaDutCsrPathDenied HumaDutFenceNextFetch.
Module PipelineDomain.
Import NoWrite PipelineOperandDecode.
Definition covered x :=
 GprPositiveLookup.encoding x \/ PipelineBranch.supported x \/
 StqProtocol.stores (LoadHistory.key x)=true \/ LoadHistory.loads (LoadHistory.key x)=true \/
 CsrPathRequest.candidate x=true \/
 (x mod 128=15 /\ (LoadHistory.key x=15 \/ LoadHistory.key x=4111)) \/
 FenceFetch.sf_key x=0x12000073 \/ PipelineSystemGates.special x \/
 x=115 \/ x=1048691 \/ x=2065694835.
Lemma subset : incl FaultLegal.selectors (map pin rows).
Proof.
 assert (A:forallb (fun k=>existsb (Z.eqb k) (map pin rows)) FaultLegal.selectors=true) by (vm_compute;reflexivity).
 intros k P. apply (proj1 (forallb_forall _ _) A) in P.
 apply existsb_exists in P as [x [I E]]. apply Z.eqb_eq in E. now subst.
Qed.
Lemma op x:bitSlice x 0 7=x mod 128.
Proof. rewrite bitSlice_alt by lia. unfold bitSlice'. rewrite Z.div_1_r. reflexivity. Qed.
Lemma pack x:
 let o:=x mod 128 in let f:=bitSlice x 12 15 in let g:=bitSlice x 25 32 in
 RdDecode.pattern x Rtype mod 2^32=g*33554432+f*4096+o /\
 RdDecode.pattern x Code mod 2^32=f*4096+o /\
 RdDecode.pattern x Short mod 2^32=o.
Proof.
 cbn [RdDecode.pattern]. rewrite op.
 pose proof (Z.mod_pos_bound x 128 ltac:(lia)) as O.
 assert (F:0<=bitSlice x 12 15<8) by exact (bitSlice_bounds 12 15 x).
 assert (G:0<=bitSlice x 25 32<128) by exact (bitSlice_bounds 25 32 x).
 repeat rewrite (PtwQuery.parts_add 0) by lia. repeat rewrite (PtwQuery.parts_add _ _ _ 12) by lia. rewrite PtwQuery.parts_add by lia.
 repeat rewrite (Z.mod_small _ (2^32)) by lia. lia.
Qed.
Lemma fields x t:RdDecode.matches_word x t=true ->
 let v:=lit t in let o:=x mod 128 in let f:=bitSlice x 12 15 in let g:=bitSlice x 25 32 in
 match kind t with
 | Code => o=v mod 128 /\ f=v/4096 /\ LoadHistory.key x=v
 | Rtype => o=v mod 128 /\ f=v/4096 mod 8 /\ g=v/33554432
 | Short => o=v
 | _ => True end.
Proof.
 unfold RdDecode.matches_word. rewrite Z.eqb_eq. cbv zeta.
 destruct (pack x) as [R [C S]].
 pose proof (Z.mod_pos_bound x 128 ltac:(lia)) as O.
 assert (F:0<=bitSlice x 12 15<8) by exact (bitSlice_bounds 12 15 x).
 destruct (kind t);try (intros;exact I).
 - rewrite C. intros ->. split;[rewrite Z.add_mod by lia; rewrite Z.mul_mod by lia;change (4096 mod 128) with 0;rewrite Z.mul_0_r,Z.mod_0_l,Z.add_0_l,!Z.mod_mod by lia;reflexivity|]. split;[apply Z.div_unique with (r:=x mod 128);[left|];lia|].
   unfold LoadHistory.key,LoadHistory.funct3,LoadHistory.opcode. rewrite op.
   pose proof (PtwQuery.parts_add (bitSlice x 12 15) (x mod 128) 3 12 ltac:(lia) ltac:(lia) F ltac:(lia)) as Y.
   unfold parts in Y. rewrite (Z.mod_small _ (2^3) F),(Z.mod_small (x mod 128) (2^12) ltac:(lia)) in Y. exact Y.
 - rewrite S. auto.
 - rewrite R. intros ->. set (g:=bitSlice x 25 32). set (f:=bitSlice x 12 15). set (o:=x mod 128). split.
   + apply Z.mod_unique with (q:=g*262144+f*32);[left|];lia.
   + split;[|apply Z.div_unique with (r:=f*4096+o);[left|];lia].
     assert (D:g*8192+f=(g*33554432+f*4096+o)/4096) by (apply Z.div_unique with (r:=o);[left|];lia).
     rewrite <-D. apply Z.mod_unique with (q:=g*1024);[left|];lia.
Qed.
Definition accepts t :=
 let v:=lit t in let o:=v mod 128 in let f:=v/4096 mod 8 in let g:=v/33554432 in
 match kind t with
 | Rtype => ((o=?51) && ((g=?0)||(g=?1)||((g=?32)&&((f=?0)||(f=?5))))) ||
            ((o=?19) && ((g=?0)||((g=?32)&&(f=?5))))
 | Short => (v=?23)||(v=?55)||(v=?111)
 | Code => ((o=?19) && negb ((v/4096=?1)||(v/4096=?5))) ||
           ((o=?99) && negb ((v/4096=?2)||(v/4096=?3))) ||
           ((o=?103) && (v/4096=?0)) || StqProtocol.stores v || LoadHistory.loads v ||
           existsb (Z.eqb v) [4211;8307;12403;20595;24691;28787] || (v=?15)||(v=?4111)
 | Full => existsb (Z.eqb v) [0x30200073;0x10200073;0x10500073;115;1048691;2065694835]
 | Fence => v=?0x12000073 end.
Lemma table:forallb accepts rows=true.
Proof. vm_compute;reflexivity. Qed.
Lemma classify st t : In t rows -> 0<=word st 209152<2^32 ->
 RdDecode.matches_word (word st 209152) t=true -> covered (word st 209152).
Proof.
 intros J B M. pose proof (proj1 (forallb_forall _ _) table t J) as A.
 pose proof (fields _ _ M) as Y. unfold accepts in A. cbv zeta in A,Y.
 unfold RdDecode.matches_word in M. apply Z.eqb_eq in M.
 set (x:=word st 209152) in *. unfold covered. destruct (kind t).
 - destruct Y as (O&F&K).
   rewrite !orb_true_iff,!andb_true_iff,!negb_true_iff,!orb_false_iff,!Z.eqb_neq,!Z.eqb_eq in A.
   destruct A as [[[[[[[U|U]|U]|U]|U]|U]|U]|U].
   + left. unfold GprPositiveLookup.encoding,GprPositiveLookup.legal. rewrite O,F. tauto.
   + right;left. unfold PipelineBranch.supported,NpcDeepRob.valid,NpcDeepVector.legal,LoadHistory.funct3.
     rewrite O,F,(proj1 U). change (NpcDeepRaw.classify 99) with 4. intuition discriminate.
   + right;left. unfold PipelineBranch.supported,NpcDeepRob.valid,NpcDeepVector.legal,LoadHistory.funct3.
     rewrite O,F,(proj1 U). change (NpcDeepRaw.classify 103) with 2. intuition discriminate.
   + do 2 right;left. now rewrite K.
   + do 3 right;left. now rewrite K.
   + do 4 right;left. unfold CsrPathRequest.candidate. now rewrite K.
   + do 5 right;left. rewrite O,K,U. exact (conj eq_refl (or_introl eq_refl)).
   + do 5 right;left. rewrite O,K,U. exact (conj eq_refl (or_intror eq_refl)).
 - do 7 right. change (lit t=x mod 2^32) in M. rewrite (Z.mod_small _ _ B) in M.
   apply existsb_exists in A as [a [I D]]. apply Z.eqb_eq in D.
   unfold PipelineSystemGates.special. cbn [In] in I. rewrite <-M,D. intuition congruence.
 - do 6 right;left. apply Z.eqb_eq in A. rewrite <- A,M. symmetry. exact (FenceFetch.canonical st).
 - rewrite !orb_true_iff,!Z.eqb_eq in A. destruct A as [[U|U]|U].
   + left. unfold GprPositiveLookup.encoding,GprPositiveLookup.legal. rewrite Y,U. tauto.
   + left. unfold GprPositiveLookup.encoding,GprPositiveLookup.legal. rewrite Y,U. tauto.
   + right;left. unfold PipelineBranch.supported,NpcDeepRob.valid,NpcDeepVector.legal.
     rewrite Y,U. change (NpcDeepRaw.classify 111) with 1. intuition discriminate.
 - left. unfold GprPositiveLookup.encoding,GprPositiveLookup.legal.
   destruct Y as (O&F&G). rewrite O,F,G. repeat rewrite ?orb_true_iff,?andb_true_iff,?Z.eqb_eq in A. tauto.
Qed.
Theorem decode init env s j :
 DutTrace.legal init env s (S j) -> StqFastTypeQNoA.rv32im s j ->
 let old:=fst(s j) in let st:=fst(s(S j)) in let i:=Slots.slot (env(S j)) in
 Priority.event (env j) (env(S j)) old i ->
 LdEnable.trap old=false -> CsrIrq.arbitration old st ->
 covered (GprOriginMatch.insn (GprOrigin.source s j i)).
Proof.
 intros L N old st i E T Arb. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 destruct (PipelineFenceDomain.asserted _ _ _ _ L E T Arb) as (k&J&F).
 apply subset in J. apply in_map_iff in J as [t [<- U]].
 rewrite (compare _ _ _ H (certified _ U)) in F.
 pose proof (proj1 (CsrPathDenied.normal _ _ H old (proj2 (EdgeRetire.active_iff _ _ _ _ L) E) Arb T)) as Acc.
 unfold i. rewrite <-(PipelineZicsrPermit.instruction _ _ _ _ L E N Acc).
 exact (classify _ t U (proj1 (PhysicalPc.get _ _ H 209152 32 197 62 ltac:(vm_compute;auto))) F).
Qed.
End PipelineDomain.
