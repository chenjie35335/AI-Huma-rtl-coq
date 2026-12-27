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
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect.
Import Frame NativeStore Pack Select.
From Huma Require Import HumaDutBus HumaDutSlots HumaDutRetire HumaDutSlotsBank1
  HumaDutCapture HumaDutCapture1 HumaDutInput HumaDutWb HumaDutEdge.
Import Bus Capture.
From Huma Require Import HumaDutDest HumaDutLoadFetch HumaDutEdgeRetire.
From Huma Require Import HumaDutLoadCore HumaDutFetchLine HumaDutRobFlags HumaDutMemoryValid
  HumaDutCsrIrq HumaDutWalkBank2 HumaDutPriority HumaDutPc.
From Huma Require Import HumaDutFetchValid HumaDutWalkBank0 HumaDutWalkBank1.
From Huma Require Import HumaDutWalkNext.
Import WalkNext.
From Huma Require Import HumaDutWalkNextGate HumaDutWalkNextRef HumaDutWalkNextMode
  HumaDutPtwNextInputs HumaDutPtwNextGate HumaDutPtwNextEdge HumaDutPtwNextObserved
  HumaDutPtwNextAligned HumaDutPtwNextTags HumaDutPtwNextKeep HumaDutPtwNextValid.
From Huma Require HumaWalkChecker.
Import WalkGate WalkRef WalkNext LoadLogic PtwInputs PtwEdge PtwObserved PtwAligned PtwTags PtwKeep.
From Huma Require Import HumaDutWalkNextPa HumaDutPtwNextQuery HumaDutPtwNextPair HumaDutStqWrite.
Import PtwQuery.
From Huma Require Import HumaDutPtwNextRecords HumaDutPtwNextBypass HumaDutPtwNextDirect
  HumaDutWalkNextIqOrigin HumaDutWalkNextIqPte HumaDutWalkNextIqLookup HumaDutWalkNextIqSaved
  HumaDutMatchFtqOrigin HumaDutMatchFtqRead HumaDutMatchFront.
From Huma Require Import HumaDutPtwNextRetire.
From Huma Require Import HumaDutPtwNextPage HumaDutWalkNextBareFtq
  HumaDutWalkNextBareTrace HumaDutWalkNextBareGroup HumaDutPtwNextItlb HumaDutMatchDiagTrace HumaDutMatchDiagJoint HumaDutMatchDiagField.
From Huma Require Import HumaDutPtwNextLookup HumaDutPtwNextLookupValid HumaDutPtwNextDelivered
  HumaDutWalkNextBare HumaDutWalkNextBareIdle.
From Huma Require Import HumaDutPtwNextLookupRecords HumaDutPtwNextLineRecords
 HumaDutFrontRetired HumaDutFrontWalk HumaDutWalkNextIqRoute HumaDutStqFastTypeQNoA
 HumaDutPipelineWalk HumaDutPipelineFetchExact HumaDutFrontContext.
From Huma Require Import HumaDutPipelineItlbGate HumaDutPipelineItlbHit HumaDutPipelineItlbValid
 HumaDutPtwNextRows HumaDutPtwNextCache HumaDutPtwNextRecent HumaDutPtwNextLineHistory HumaDutPtwNextRefFault
 HumaDutPipelineFetchClean HumaDutPipelineTrapStepRecords HumaDutPipelineMajorRetired HumaDutPipelineFetchReport
 HumaDutPipelineClosure HumaDutLdEnable HumaDutCsrIrq HumaDutReadRoute.
From Huma Require Import HumaDutPipelineFetchValidBits HumaDutPtwNextRefResult HumaDutPtwNextRefRecords
 HumaDutPtwNextIwalk HumaDutPtwNextLookupAccess HumaDutPtwNextAccess HumaDutStq HumaDutPtwNextWays HumaDutPtwNextHot
 HumaDutArbBus HumaDutReclaim HumaDutNpcDeepBackLeast HumaDutPtwNextSelect.
From Huma Require HumaPtwAccess.
From Huma Require Import HumaDutPtwNextPhysical.
From Huma Require Import HumaDutPipelineFetchPage HumaDutPipelinePacketTail HumaDutPipelineDataPacket.
From Huma Require Import HumaDutPipelineFetchHit HumaDutPipelineFetchHitTail HumaDutPipelineFetchMiss HumaDutPipelineFetchSlowPath
 HumaDutPipelineFetchSlowFault HumaDutPipelineFetchSlowAddress HumaDutPipelineFetchSlowBits HumaDutPtwNextFetch HumaDutPtwNextResult HumaDutPtwNextPayload HumaDutPtwNextTranslated.
From Huma Require Import HumaDutPipelineVpnHit HumaDutPipelineVpnWrite HumaDutPipelineVpnResponse HumaDutPtwNextLayout
 HumaDutWalkNextBarePhase HumaDutPipelineFtqFault HumaDutSlotsBank0 HumaDutCapture0.
Module PipelineVpnOrigin.
Import PipelineFetchReport.
Section Run.
Variables (init:State) (env:nat->State) (s:nat->IFF).
Hypothesis same:forall j, DutTrace.legal init env s j -> (0<j)%nat -> PtwValid.ready (fst(s j)) PtwValid.inst_c=true -> word (fst(s j)) 262132=word (fst(s j)) 271567.
Lemma source j u:
 DutTrace.legal init env s (S j) -> (0<u<=j)%nat ->
 let st:=fst(s u) in flag st 177151=true -> flag st 160120=true ->
 exists v, (0<v<=u)%nat /\ PtwValid.ready (fst(s v)) PtwValid.inst_c=true /\
 word st 329497=PtwAligned.packet (fst(s v)) true /\
 bitSlice (PtwTags.stored_v (fst(s v)) true) 10 20=bitSlice (word st 158937) 10 20.
Proof.
 intros L J st P Done.
 pose proof (PtwPair.earlier _ _ _ _ L u ltac:(lia)) as Lu.
 destruct (Stq.on_trace _ _ _ _ Lu) as [d [H U]]. fold st in H,U.
 destruct (flag st 177152) eqn:B.
 - destruct (PtwBypass.lookup _ _ _ _ Lu ltac:(unfold PtwDirect.bypassed;fold st;rewrite P,B;reflexivity)) as [Z D].
   exists u. split;[lia|]. split;[exact Z|]. split;[exact D|].
   change (bitSlice (word st 271567) 10 20=bitSlice (word st 158937) 10 20).
   destruct (flag st 160006) eqn:A.
   + pose proof (same u Lu ltac:(lia) Z) as Q. fold st in Q. rewrite <-Q. exact (PipelineVpnHit.early _ _ H A).
   + assert (Y:flag st 329870=true).
     { pose proof (CsrIrq.lor _ _ H 177152 393 171 160006 329870 _ _ ltac:(vm_compute;reflexivity)
         (tap_bit _ _ H 160006 156 334 ltac:(vm_compute;auto))
         (tap_bit _ _ H 329870 391 749 ltac:(vm_compute;auto))) as X.
       rewrite (ReadRoute.bit_value _ _ _ _ X),A in B. exact B. }
     rewrite (PipelineVpnResponse.eqpin _ _ H (proj1 (PipelineFetchSlowFault.status _ _ H U P Done Y))). reflexivity.
 - assert (T:flag st 159860=true) by (destruct (PipelineFetchMiss.route _ _ H U P Done);congruence).
   destruct (PipelineFetchHit.hit _ _ H T) as [q X].
   destruct (PipelineItlbValid.history _ _ _ _ q Lu ltac:(lia) (PipelineItlbHit.selected _ _ _ H X)) as (v&Last&W).
   destruct (PtwItlb.delivered _ _ _ _ L u v J (or_intror (ex_intro _ q (conj P (conj B (conj X Last)))))) as [V [Z D]].
   pose proof (same v (PtwPair.earlier _ _ _ _ L v ltac:(lia)) ltac:(lia) Z) as Eq.
   pose proof (PipelineVpnWrite.remembered _ _ _ _ q v Lu (proj1 (PtwLayout.member _ (PtwLayout.selected_in _ _ _ X))) Last W Eq) as M.
   exists v. split;[exact V|]. split;[exact Z|]. split;[exact D|].
   change (bitSlice (word (fst(s v)) 271567) 10 20=bitSlice (word st 158937) 10 20).
   rewrite <-Eq,<-M. exact (PipelineVpnHit.selected _ _ _ H X).
Qed.

Lemma address_tag v req pc :
 0<=v<2^20 -> bitSlice v 10 20=bitSlice (bitSlice req 12 32) 10 20 ->
 pc/64=req/64 -> v/1024=bitSlice pc 22 32.
Proof.
 intros V A P.
 change (bitSlice v 10 20=StqWrite.cut (StqWrite.cut req 12 20) 10 10) in A.
 rewrite WalkPhase.nested in A by lia. change (bitSlice v 10 20=bitSlice req 22 32) in A.
 rewrite !bitSlice_alt in A by lia. rewrite bitSlice_alt by lia. unfold bitSlice' in A. unfold bitSlice'.
 assert (Q:pc/2^22=req/2^22).
 { change (pc/(64*65536)=req/(64*65536)). rewrite <-!Z.div_div,P by lia. reflexivity. }
 rewrite Q,<-A. symmetry. apply Z.mod_small.
 split;[apply Z.div_pos|apply Z.div_lt_upper_bound];lia.
Qed.
Variables (j:nat).
Let old:=fst(s j).
Let i:=Slots.slot (env(S j)).
Let va:=prior old i pc pc_in.
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:PipelineClosure.selected env s j.
Hypothesis N0:StqFastTypeQNoA.rv32im s (S j).
Let N:StqFastTypeQNoA.rv32im s j:=fun t m T=>N0 t m (Nat.lt_trans _ _ _ T (Nat.lt_succ_diag_r j)).
Lemma shape (On:PtwLineRecords.enabled old=true):
 exists r v,
 bitSlice (WalkNext.fetch old i) 96 128=(r*1024+bitSlice va 22 32)*4 /\
 (PtwRefFault.table (root old i)=true ->
   bitSlice (WalkNext.fetch old i) 64 96=(bitSlice (root old i) 10 30*1024+v mod 1024)*4).
Proof.
 destruct (PipelineFetchHitTail.exists_lookup _ _ _ _ L E N0) as (t&u&Q).
 pose proof (DutEdge.previous _ _ _ _ L) as Prev.
 pose proof (PipelineWalk.context _ _ _ _ L E N t u Q) as Ctx.
 unfold FrontContext.context in Ctx. injection Ctx as Sat M.
 destruct Q as (Path&(h&k&p&C&_)&_&Ready&Latest&[[Ub Bt] J]&V&_).
 pose proof (PtwPair.earlier _ _ _ _ L u ltac:(lia)) as Lu.
 destruct (Stq.on_trace _ _ _ _ Lu) as [d [H U]].
 assert (P:flag (fst(s u)) 177151=true).
 { apply (PipelineFetchValidBits.enabled _ _ H V). unfold PtwLineRecords.enabled. rewrite Sat,M. exact On. }
 destruct (PtwDelivered.history _ _ _ _ L h k t u C Latest) as [[VA _] _].
 destruct (PtwRetire.routed _ _ _ _ L h k t u C Latest) as (_&_&Link).
 destruct C as (Ft & Src & Origin & _).
 destruct (MatchFront.selected _ _ _ _ _ _ _ Prev Ft Src) as [[K M0] _].
 pose proof (PtwPair.earlier _ _ _ _ L k ltac:(lia)) as Lk.
 pose proof (PtwPair.earlier _ _ _ _ L t ltac:(lia)) as Lt.
 pose proof (WalkIqLookup.valid _ _ _ _ _ Lk Origin) as Wt.
 destruct (PtwLookupValid.valid _ _ _ _ _ Lt Wt Latest) as [Done _].
 destruct (source j u L ltac:(lia) P Done) as (v&Vb&Z&D&Tag).
 destruct v as [|v];[lia|].
 pose proof (PtwPair.earlier _ _ _ _ L (S v) ltac:(lia)) as Lv.
 destruct (Frame.at_edge _ _ _ _ Lv) as [a A].
 destruct (PtwAligned.aligned _ _ _ _ true Lv Z) as (_&Root&_&Child).
 destruct (PtwLookup.delivered _ _ _ _ _ Lt Wt Latest) as [X _].
 pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as B. fold i in B.
 assert (G:WalkFtq.guards old i).
 { intros n R. exact (PipelineFtqFault.ports _ _ _ _ Prev N i B n ltac:(lia)). }
 destruct (WalkFtq.aligned _ _ _ _ L E G) as [Y Y0].
 rewrite Y in Y0. change (va/64=WalkPa.base old i/64) in Y0. fold old i in VA. rewrite VA,X in Y0.
 rewrite (PtwLookupRecords.tag _ _ H) in Tag.
 pose proof (address_tag _ _ _ (proj1 (PhysicalPc.get _ _ A 271567 20 874 315 ltac:(vm_compute;auto))) Tag Y0) as T.
 change (PtwTags.stored_v (fst(s(S v))) true/1024=bitSlice va 22 32) in T.
 destruct Link as (_&_&C1&C0&R).
 fold old i in C1,C0,R. rewrite D in C1,C0,R.
 change (root old i=PtwObserved.pte (PtwAligned.packet (fst(s(S v))) true)) in R.
 exists (PtwTags.stored_r (fst(s(S v))) true),(PtwTags.stored_v (fst(s(S v))) true).
 split;[rewrite C1,Root,T;reflexivity|].
 unfold PtwRefFault.table. rewrite !andb_true_iff,R. intros [[Desc _] _].
 rewrite C0,(Child Desc),bitSlice_alt by lia. reflexivity.
Qed.

Definition addresses :=
 bitSlice (WalkNext.fetch old i) 96 128/4096=bitSlice (word old 235481) 0 20 /\
 (PtwRefFault.table (root old i)=true ->
   bitSlice (WalkNext.fetch old i) 64 96/4 mod 1024=bitSlice va 12 22).
Theorem reduce (On:PtwLineRecords.enabled old=true):
 PipelineFetchValidBits.addresses env s j <-> addresses.
Proof.
 destruct (shape On) as (r&v&A&B).
 unfold PipelineFetchValidBits.addresses,addresses,PipelineFetchExact.upper,PipelineFetchExact.lower.
 fold old i va. rewrite A.
 assert (F:forall W X Y Z:Prop,(W<->Y)->(X<->Z)->((W /\ X)<->(Y /\ Z))) by tauto. apply F.
 - pose proof (bitSlice_bounds 22 32 va) as V. change (0<=bitSlice va 22 32<1024) in V.
   assert (D:(r*1024+bitSlice va 22 32)*4/4096=r).
   { symmetry. apply Z.div_unique with (r:=bitSlice va 22 32*4);lia. }
   rewrite D. lia.
 - split;intros X T;specialize (X T);rewrite (B T) in X;rewrite (B T);
   assert (U:((bitSlice (root old i) 10 30*1024+v mod 1024)*4)/4 mod 1024=v mod 1024)
     by (rewrite Z.div_mul,Z.add_comm,Z.mod_add,Z.mod_mod by lia;reflexivity);
   try rewrite U in X;try rewrite U;lia.
Qed.
End Run.
End PipelineVpnOrigin.

