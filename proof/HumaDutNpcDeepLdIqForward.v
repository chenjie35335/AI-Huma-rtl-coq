From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus
  HumaDutInput HumaDutSlots HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2
  HumaDutSlotsBank3 HumaDutSlotsBank4 HumaDutRetire HumaDutWbBase.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge HumaDutLoadCore HumaDutReadZero HumaDutMatchDecodeBus
 HumaDutRobDoneHead HumaDutRobDoneCursor HumaDutCsrIrq HumaDutReadRoute HumaDutIssueHistory HumaDutMatchPipeEdge HumaDutPipelineIssue.
From Huma Require Import HumaDutPipelineOccupancy HumaDutNpcDeepLdIqStage HumaDutNpcDeepLdIqReady HumaDutNpcDeepLdIqOcc HumaDutWbRobMask HumaDutGprPermitPins HumaDutGprPositiveMask HumaDutStq HumaDutRobFlags HumaDutReclaim HumaDutNpcBankCheck HumaDutResultCheck.
From Huma Require Import HumaDutNpcDeepLdIqLayout HumaDutNpcDeepLdIqActive HumaDutNpcDeepLdIqWrite
 HumaDutNpcDeepLdIqRead HumaDutNpcDeepLdIqOneHot HumaDutNpcDeepLdIqStay HumaDutNpcDeepLdIqPop
 HumaDutNpcDeepLdIqExclusive HumaDutNpcDeepLdIqOrder HumaDutNpcDeepLdIqAllocated HumaDutNpcDeepLdIqSingle
 HumaDutNpcDeepLdIqGrant HumaDutNpcDeepLdIqCurrent HumaDutNpcDeepLdIqEdge HumaDutNpcDeepLdIqFf
 HumaDutNpcDeepLdPulse HumaDutNpcDeepLdSample HumaDutNpcDeepLdLine HumaDutGprIqMask
 HumaDutWbRobRetained HumaDutGprOpIqPacket HumaDutMatchExtract.
Import Bus LoadLogic ReadZero NpcDeepLdIqLayout NpcDeepLdIqReady NpcDeepLdIqStage NpcDeepLdIqStay
  WbRobRetained NpcDeepLdIqEdge.
From Huma Require Import HumaDutNpcDeepLdIqHistory HumaDutNpcDeepLdIqCount HumaDutNpcDeepLdIqDispatch
 HumaDutNpcDeepLdIqTree HumaDutNpcDeepLdIqRoute HumaDutNpcDeepLdIqRequest
 HumaDutRobDoneEnqueue HumaDutRobDoneDispatch HumaDutWbRobEnqueue HumaDutStqWrite HumaDutMatchTree
 HumaDutLdOwnerOrigin HumaDutMatchDispatch HumaDutNpcDeepLdArrival HumaDutLdOwnerHistory HumaDutMatchPipeEdge.
Import NpcDeepLdIqHistory NpcDeepLdSample.
From Huma Require Import HumaDutNpcDeepLdIqOrigin HumaDutNpcDeepLdIntact HumaDutNpcDeepLdWindow HumaDutNpcDeepLdState HumaDutLdOwnerRead HumaDutWbRobTransition HumaDutWbRobFall HumaDutStqFastTypeQPlain HumaDutNpcDeepPartGeneration.
Import NpcDeepLdIqOrigin NpcDeepLdWindow NpcDeepLdIntact NpcDeepLdArrival.
From Huma Require Import HumaDutNpcDeepLdIqUnique HumaDutNpcDeepLifeWait HumaDutRobDoneGrant HumaDutCsrIrq HumaDutReadRoute.
From Huma Require Import HumaDutNpcDeepLdIqTagStep HumaDutNpcDeepLdIqLive HumaDutNpcDeepLdIqMaskPins
 HumaDutStqFastTypeQBClear HumaDutStqFastTypeQBTrace HumaDutStqFastTypeQBDispatch HumaDutStqFastTypeQBOr
 HumaDutStqFastTypeQBMatrix HumaDutRobDoneOffers HumaDutMatchFtqLogic HumaDutNpcDeepMaskBase.

From Huma Require Import HumaDutNpcDeepLdIqLifetime HumaDutNpcDeepLdArmed HumaDutExLoadAgUpdate HumaDutLdOwnerUpdate.
Import NpcDeepLdArmed.

From Huma Require Import HumaDutNpcDeepLdIqGuard HumaDutLdOwnerPins HumaDutStqUpdate
 HumaDutLdOwnerPaths HumaDutLdOwnerMux HumaDutLdOwnerEnable HumaDutLdOwnerWinner
 HumaDutLdOwnerMatrix HumaDutLdOwnerClass HumaDutLdOwnerMatrixRead HumaDutLdOwnerShift
 HumaDutLdOwnerRank HumaDutLdOwnerUnique HumaDutNpcDeepLdPosition HumaDutRobDoneTally.
Import Stq StqUpdate StqWrite LdOwnerPaths LdOwnerMux LdOwnerMatrix LdOwnerClass
 LdOwnerMatrixRead LdOwnerShift LdOwnerHistory NpcDeepLdIqGuard.

From Huma Require Import HumaDutNpcDeepLdIqSources HumaDutNpcDeepLdIqCard
 HumaDutArbMarks HumaDutStqDataForward HumaDutSqNextWaveCert HumaDutSqNextCert
 HumaDutExLoadAgSelect HumaDutRobDoneSend.

From Huma Require Import HumaDutNpcDeepLdIqMatrix HumaDutStqFastTypeQSend.
Module NpcDeepLdIqForward.
Import StqFastTypeQSend.
Definition inv_ld i:=nth i [Pin 220343 107 203;Pin 220371 107 265;Pin 220400 107 296;Pin 220429 107 324;
 Pin 220458 107 349;Pin 220486 107 371;Pin 220514 107 390;Pin 220543 107 400] (Pin 0 0 0).
Definition pins p:=let i:=ordinal p in
 drives (inv_ld i) 1 (VExprUniOp VUniNot (ref (LdOwnerRank.source i))) /\
 drives (ld i) 1 (VExprBinOp VBinLOr (ref (inv_ld i)) (ref (enable (fst p)))) /\
 at_pin (enable (fst p)) 1.
Lemma valid:Forall pins lanes.
Proof. do 8 (apply Forall_cons;[vm_compute;repeat constructor|]);constructor. Qed.
Lemma exists_port i:(i<8)%nat -> exists p,In p lanes /\ ordinal p=i.
Proof.
 intro I. assert (E:map ordinal lanes=[7;6;5;4;3;2;1;0]%nat) by reflexivity.
 assert (T:In i (map ordinal lanes)) by (rewrite E;cbn;lia).
 apply in_map_iff in T as (p&P&J). exists p;auto.
Qed.
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Lemma active i:fired st i -> LdOwnerRank.req st i=true /\ flag_of st (ld i)=true.
Proof.
 intros [[I T] W]. destruct (checked i I) as (K&P&F&A&L&B&O&C&N&D&_).
 apply andb_true_iff in T as [T _]. rewrite <- K in T. pose proof (passed _ _ H _ _ _ P T) as V.
 unfold flag_of in V. rewrite (ReadRoute.bit_value d st _ _ (LdOwnerClass.both _ _ H _ _ _ _ _ F
    (RobTally.offered d st H i I) (flagbit _ _ H _ A))) in V.
 apply andb_true_iff in V as [R V]. unfold flag_of in V.
 split.
 - pose proof (flagbit _ _ H _ (proj1 (proj2 (NpcDeepLdIqRequest.ports _ I)))) as X.
   pose proof (LdOwnerClass.both _ _ H _ _ _ _ _ (NpcDeepLdIqSources.incoming _ I)
    (RobTally.offered d st H i I) X) as Y. rewrite W,R in Y. exact (ReadRoute.bit_value _ _ _ _ Y).
 - assert (U:at_pin (stg i) 1) by (unfold at_pin,Frame.located;unfold drives in O;rewrite O;split;reflexivity).
   rewrite (ReadRoute.bit_value _ _ _ _ (Stq.conjunction _ _ H _ _ _ _ _ L (flagbit _ _ H _ B)
       (flagbit _ _ H _ U))) in V. exact (proj1 (andb_prop _ _ V)).
Qed.
Lemma grant p:In p lanes -> fired st (ordinal p) -> flag_of st (enable (fst p))=true.
Proof.
 intros P F. destruct (active _ F) as [A G].
 pose proof (proj1 (proj1 F)) as I. destruct (proj1 (Forall_forall _ _) valid _ P) as (N&O&E).
 pose proof (flagbit _ _ H _ (proj1 (LdOwnerRank.valid _ _ I I))) as X.
 unfold LdOwnerRank.req in A. rewrite A in X.
 pose proof (CsrIrq.lor _ _ H _ _ _ _ _ _ _ O (Stq.neg _ _ H _ _ _ N X) (flagbit _ _ H _ E)) as Y.
 unfold flag_of in G. rewrite (ReadRoute.bit_value _ _ _ _ Y) in G. exact G.
Qed.
Lemma routes p:In p lanes -> fired st (ordinal p) ->
 let i:=LdOwnerRank.rank st (ordinal p) in 0<=i<8 /\ In p (selected st i lanes).
Proof.
 intros P F i. pose proof (proj1 (proj1 F)) as I.
 destruct (proj1 (Forall_forall _ _) axes _ P) as (_&_&K&_&D).
 destruct (proj1 (Forall_forall _ _) legal_inputs _ P) as (o&O&L).
 destruct L as (_&_&_&_&_&_&_&_&_&_&_&_&_&_&Q).
 pose proof (LdOwnerShift.power _ _ H _ _ I D) as W.
 destruct (proj1 (Forall_forall _ _) valid _ P) as (_&_&E).
 pose proof (flagbit _ _ H _ E) as X. rewrite (grant _ P F) in X.
 pose proof (LoadLogic.mux d st H _ _ _ _ _ _ _ _ _ 0 Q ltac:(lia) X W
   (conj (A:=0<=0<2^8) ltac:(lia) eq_refl)) as U0.
 pose proof (Stq.result _ _ H _ _ _ _ Q (proj2 U0)) as Z0.
 assert (B:0<=i<8) by (unfold i,LdOwnerRank.rank;pose proof (RobTally.range (LdOwnerRank.req st) (ordinal p));lia).
 split;[exact B|]. apply filter_In. split;[exact P|].
 unfold choice,grab,cut. rewrite Z0,Reclaim.extract by lia.
 unfold flag_of. rewrite K,(proj1 (andb_prop _ _ (proj2 (proj1 F)))).
 change (Z.testbit (2^i) i=true). apply Z.pow2_bits_true;lia.
Qed.
Theorem push m:fired st m ->
 let q:=NpcDeepLdIqOrigin.addr st m in 0<=q<64 -> LdOwnerUpdate.allocated st q=true.
Proof.
 intros F. destruct (exists_port _ (proj1 (proj1 F))) as (p&P&J). rewrite <-J in F |- *.
 destruct (routes _ P F) as [I G]. exact (NpcDeepLdIqMatrix.push _ _ H _ _ I G).
Qed.
End Run.
End NpcDeepLdIqForward.
