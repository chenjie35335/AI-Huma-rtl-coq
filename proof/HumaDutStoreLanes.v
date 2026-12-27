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
From Huma Require Import HumaDutLdRefine HumaDutLdClass HumaDutLdFault HumaDutReadTree.
From Huma Require Import HumaDutMemStep HumaDutMemAlign.
Module StoreLanes.
Lemma physical d st (H:observed d st) :
  PhysicalGuard.active st -> LoadDecode.accepted st = true ->
  LdClass.memory st -> flag st 99521 = false ->
  let w := LoadDecode.raw_size st in let a := LoadAddress.address st in
  a mod 4096 = LoadAddress.va st mod 4096 /\
  (w = 32 -> a mod 4 = 0) /\ (w = 16 -> a mod 2 = 0).
Proof.
  intros A E M N w a.
  destruct (MemAlign.aligned_va d st H A E M N) as [X Y].
  rewrite (LdRefine.vector _ _ H A E M) in N. apply orb_false_iff in N as [_ F].
  pose proof (MemAlign.translated_low d st H F) as P.
  change (a mod 4096 = LoadAddress.va st mod 4096) in P. split;[exact P|].
  split;intro C.
  - rewrite <- (Z.mod_mod_divide a 4096 4 ltac:(exists 1024;reflexivity)),P,
      Z.mod_mod_divide by (exists 1024;reflexivity). exact (X C).
  - rewrite <- (Z.mod_mod_divide a 4096 2 ltac:(exists 2048;reflexivity)),P,
      Z.mod_mod_divide by (exists 2048;reflexivity). exact (Y C).
Qed.
Definition correct f a data op rs :=
  let off := a mod 4 in
  HumaStore.strb f off mod 16 = Z.shiftl (Z.ones (bits op / 8)) off /\
  Z.shiftr (HumaStore.aligned_data f off data) (8*off) mod 2^(bits op) =
    Z.land rs (MemStep.mask op).
Lemma lanes f a data op rs :
  0<=f<4 -> HumaStore.width f = bits op ->
  (bits op = 32 -> a mod 4 = 0) -> (bits op = 16 -> a mod 2 = 0) ->
  Z.land data (MemStep.mask op) = Z.land rs (MemStep.mask op) ->
  (correct f a data op rs <-> f <> 3).
Proof.
  intros B W X Y V. unfold correct. cbv zeta.
  rewrite <- W in X,Y |- *. split.
  - intros [P _] ->. change (0 = Z.shiftl 15 (a mod 4)) in P.
    rewrite (X eq_refl) in P. discriminate P.
  - intro N.
    assert (A:HumaStore.aligned f (a mod 4)).
    { unfold HumaStore.aligned. pose proof (Z.mod_pos_bound a 4 ltac:(lia)).
      assert (f=0 \/ f=1 \/ f=2) as [->|[->| ->]] by lia.
      - left;auto.
      - right;left. split;[reflexivity|]. specialize (Y eq_refl).
        rewrite <- (Z.mod_mod_divide a 4 2 ltac:(exists 2;reflexivity)) in Y.
        assert (a mod 4=0 \/ a mod 4=1 \/ a mod 4=2 \/ a mod 4=3) as [K|[K|[K|K]]] by lia;
        rewrite K in Y |- *;try discriminate Y;auto.
      - right;right;split;[reflexivity|exact (X eq_refl)]. }
    destruct (HumaStore.aligned_lanes _ _ A) as [D [_ [_ [T [U _]]]]].
    split.
    + rewrite U,T,D. replace (8*2^f/8) with (2^f) by (rewrite Z.mul_comm,Z.div_mul by lia;reflexivity).
      reflexivity.
    + rewrite HumaStore.aligned_readback by exact A. rewrite W,<- V.
      unfold MemStep.mask,bits. destruct (8227 =? op),(4131 =? op);reflexivity.
Qed.
Theorem on_trace start env snapshots j :
  DutTrace.legal start env snapshots (S j) ->
  let st := fst (snapshots (S j)) in let prev := fst (snapshots j) in
  let i := Slots.slot (env (S j)) in let q := qid prev i in
  let x := NoWrite.insn prev i in
  PhysicalGuard.active st -> CsrIrq.arbitration prev st ->
  PhysicalChecker.matching prev st i -> LdEnable.trap prev = false ->
  MemStep.contract snapshots j i -> Npc.ty prev i = 6 ->
  pa prev q mod 4096 = LoadAddress.va st mod 4096 /\
  (correct (func prev q) (pa prev q) (StqTrace.operand prev q)
    (LoadHistory.key x) (MemStep.operand st i x) <-> func prev q <> 3).
Proof.
  intros L st prev i q x A C M T K Ty. apply orb_false_iff in T as [I S].
  destruct (Frame.at_edge _ _ _ _ L) as [d H].
  pose proof (RdStep.accepted d st prev H A C I S) as E.
  pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as B.
  pose proof (FetchLine.previous _ _ _ _ i L B) as X. fold st prev in X.
  pose proof (LoadFetch.fetch _ _ _ _ L A) as R. fold st i in R.
  rewrite E,X,<- (M (or_intror E)) in R. change (word st 209152 = x) in R.
  destruct K as [_ [[D _] P]]. unfold IFW in prev,st. fold prev st i in D,P.
  destruct (P Ty) as (_ & _ & _ & _ & Addr & W & V).
  fold q x in Addr,W,V,D. rewrite Ty,Z.eqb_refl in D.
  assert (F:LoadDecode.store st = true).
  { unfold LoadDecode.store,hit. rewrite LoadHistory.canonical,R. exact (eq_sym D). }
  rewrite (proj2 C I) in S.
  destruct (physical d st H A E (or_intror F) S) as [Page [Word Half]].
  rewrite (StoreDecode.width_ok _ F) in Word,Half.
  unfold StoreDecode.size,hit in Word,Half. rewrite LoadHistory.canonical,R in Word,Half.
  pose proof (DutEdge.previous _ _ _ _ L) as Old.
  pose proof (proj1 (StqTrace.on_trace _ _ _ _ i Old B)) as Q.
  destruct (StqHistory.on_trace _ _ _ _ q Old Q) as [Data [PA Func]].
  fold prev in Data,PA,Func. rewrite <- Data in V. rewrite <- Func in W. rewrite <- PA in Addr.
  change (pa prev q = LoadAddress.address st) in Addr. rewrite Addr. split;[exact Page|].
  exact (lanes (func prev q) _ _ _ _ (Z.mod_pos_bound (word prev (base q + 6)) 4 ltac:(lia)) W Word Half V).
Qed.
End StoreLanes.
