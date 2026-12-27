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
From Huma Require Import HumaDutBus HumaDutSlots.
Import Bus.
From Huma Require Import HumaDutLoadCore HumaDutInput HumaDutEdge HumaDutCapture
  HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2 HumaDutSlotsBank3
  HumaDutSlotsBank4 HumaDutCapture2 HumaStore.
Import Capture.
From Huma Require Import HumaDutStq HumaDutStqLanes HumaDutStqPack HumaDutStqArray.
Import Stq StqPack StqArray.
From Huma Require Import HumaDutStqRead HumaDutStqPorts0 HumaDutStqPorts1.
From Huma Require Import HumaDutStqTrace HumaDutStqUpdate HumaDutStqWrite LatestVisibleWrite.
From Huma Require Import HumaDutStqHistory HumaDutStoreBus HumaDutStoreDecode
 HumaDutStoreDecodeData HumaDutLoadAddress.
From Huma Require Import HumaDutStqCommit HumaDutStqGates0 HumaDutStqGates1
  HumaDutStqEffects HumaDutLoadHistory HumaDutLoadFetch HumaDutLoadDecode
  HumaDutNpc HumaDutNpcRob HumaDutEdgeRetire.
Import StqTrace StqCommit StqHistory StqWrite.
From Huma Require Import HumaDutStqProtocol HumaDutReadRoute.
Import StqProtocol LoadLogic.
From Huma Require Import HumaDutSqWbd HumaDutSqCursor.
Import SqWbd SqCursor.
From Huma Require Import HumaDutSqGates.
Import SqGates.
From Huma Require Import HumaDutSqPrefix HumaDutCsrIrq HumaDutLdEnable HumaDutRobFlags.
From Huma Require Import HumaDutSqFlush HumaDutUpstream.
From Huma Require Import HumaDutSqNormal HumaDutNoWrite HumaDutLdStep HumaDutRdStep HumaDutChecker
  HumaDutRead HumaDutReadLanes HumaDutReadZero HumaDutRetire HumaDutFetchLine HumaDutLdTrace HumaDutCapture0.
From Huma Require Import HumaDutMemStep HumaDutStqDataHistory HumaDutStqDataBridge.
From Huma Require Import HumaDutStqDataMem HumaDutSqNextPermit.
From Huma Require Import HumaDutSqNextMem HumaDutStqDataIssue HumaDutStqDataExecute.
From Huma Require Import HumaDutStqDataFinal HumaDutExLoadFields.
From Huma Require Import HumaDutStqDataResolve HumaDutStqDataResolved.
From Huma Require Import HumaDutSqNextReplay HumaDutPriority HumaDutMatchReplay.
From Huma Require Import HumaDutSqNormal HumaDutSqNextGeneration HumaDutReadTrace HumaDutStoreTrace HumaDutCsrEvent HumaDutStqStaResult HumaDutStqStaHistory.
From Huma Require Import HumaDutStoreSingle HumaDutStoreLanes HumaDutStqStaWitness
 HumaDutStqStaReference HumaDutStqStaReg HumaDutStqStaFields.
From Huma Require Import HumaDutStqFastCode HumaDutStqFastSingle HumaDutStqFastChecker
 HumaDutRs2 HumaDutLdRefine HumaDutLdClass HumaDutLdFault HumaDutReadTree HumaDutMemAlign.
Module StqFastPayload.
Lemma aligned f a :
 (f=0 \/ f=1 \/ f=2) ->
 (HumaStore.width f = 32 -> a mod 4 = 0) ->
 (HumaStore.width f = 16 -> a mod 2 = 0) ->
 HumaStore.aligned f (a mod 4).
Proof.
 intros [->|[->| ->]] X Y.
 - left. split;[reflexivity|apply Z.mod_pos_bound;lia].
 - right;left. split;[reflexivity|]. specialize (Y eq_refl).
   rewrite <- (Z.mod_mod_divide a 4 2 ltac:(exists 2;reflexivity)) in Y.
   pose proof (Z.mod_pos_bound a 4 ltac:(lia)).
   assert (a mod 4=0 \/ a mod 4=1 \/ a mod 4=2 \/ a mod 4=3) as [K|[K|[K|K]]] by lia;
   rewrite K in Y |- *;try discriminate Y;auto.
 - right;right;split;[reflexivity|exact (X eq_refl)].
Qed.
Theorem on_trace start env snapshots j :
 DutTrace.legal start env snapshots (S j) ->
 let st:=fst (snapshots (S j)) in let prev:=fst (snapshots j) in
 let i:=Slots.slot (env (S j)) in let q:=qid prev i in let x:=NoWrite.insn prev i in
 PhysicalGuard.active st -> CsrIrq.arbitration prev st ->
 PhysicalChecker.matching prev st i -> LdEnable.trap prev=false ->
 MemStep.contract snapshots j i -> Npc.ty prev i = 6 ->
 StqStaWitness.width_path env snapshots j q x ->
 func prev q <> 3 /\ StqFastSingle.path env snapshots j i /\
 StqFastChecker.observed_payload prev i (raw_key st i) (StoreDecodeData.rs2 st) /\
 StoreSingle.field env snapshots j i 23 /\ PhysicalEvent.passes st 23.
Proof.
 intros L st prev i q x A C M T K Ty W.
 destruct (StqFastCode.on_trace _ _ _ _ L A C M T K Ty W) as (_ & Fc & N & V).
 pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as I.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (proj1 (StqTrace.on_trace _ _ _ _ i P I)) as Q.
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof T as TT. apply orb_false_iff in TT as [Irq S].
 pose proof (RdStep.accepted d st prev H A C Irq S) as E.
 pose proof (FetchLine.previous _ _ _ _ i L I) as X. fold st prev in X.
 rewrite <- (M (or_intror E)) in X. fold (NoWrite.insn prev i) in X. fold x in X.
 destruct K as [_ [[D _] B]]. change ((Npc.ty prev i =? 6) = stores (LoadHistory.key x)) in D.
 rewrite Ty,Z.eqb_refl in D. symmetry in D.
 destruct (B Ty) as (_ & _ & _ & _ & Addr & _).
 destruct (StqHistory.on_trace _ _ _ _ q P Q) as (_ & PA & _).
 assert (AddrEq : pa prev q = LoadAddress.address st) by exact (eq_trans PA Addr).
 destruct (StqFastCode.decoded _ _ _ _ _ _ P Q D W) as (_ & Codes & _ & Width).
 assert (Fire:fires st i=true).
 { unfold st,i. rewrite (Upstream.store_fire _ _ _ _ L A C). fold st prev i.
   unfold raw_key. rewrite T,X,D. reflexivity. }
 fold prev q in Width,Codes. assert (Al:HumaStore.aligned (func prev q) (pa prev q mod 4)).
 { rewrite AddrEq. apply (aligned _ _ Codes).
   all: pose proof (LoadFetch.fetch _ _ _ _ L A) as R; fold st i in R; rewrite E,X in R;
   assert (F:LoadDecode.store st = true)
    by (unfold LoadDecode.store,hit;rewrite LoadHistory.canonical,R;exact D);
   rewrite (proj2 C Irq) in S;
   destruct (StoreLanes.physical d st H A E (or_intror F) S) as [_ [Word Half]];
   rewrite (StoreDecode.width_ok _ F) in Word,Half;
   unfold StoreDecode.size,hit in Word,Half;rewrite LoadHistory.canonical,R in Word,Half;
   rewrite Width;assumption. }
 assert (Path:StqFastSingle.path env snapshots j i).
 { unfold StqFastSingle.path. fold st prev q. rewrite X. exact (conj W Al). }
 assert (Ref:StoreDecodeData.rs2 st=MemStep.operand st i x).
 { assert (R:ReadTrace.matching st i).
   { intros _ B0. unfold st,i. rewrite (Capture.previous _ _ _ _ _ _ _ L instruction_ff),
       (FetchLine.previous _ _ _ _ _ L I). exact (M (or_intror B0)). }
   exact (eq_trans (Rs2.on_trace _ _ _ _ L A R
      (eq_trans (proj1 (StqProtocol.fetch _ _ _ _ L A)) Fire)) (MemStep.source_value _ _ _ _ L)). }
 assert (O:StqFastChecker.observed_payload prev i (raw_key st i) (StoreDecodeData.rs2 st)).
 { unfold raw_key. rewrite X,Ref. exact (proj2 (StqFastChecker.bridge _ _ _ _ _ _ _ P I D W Al) V). }
 pose proof (proj2 (StqFastChecker.field23 _ _ _ _ _ L I (fun _=>Path)) (fun _=>O)) as G.
 refine (conj N (conj Path (conj O (conj G _)))).
 exact (StoreSingle.on_trace _ _ _ _ 23%nat L ltac:(cbn;auto) (fun _=>G)).
Qed.
End StqFastPayload.
