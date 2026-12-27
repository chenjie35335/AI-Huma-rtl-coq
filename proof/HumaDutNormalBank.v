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
From Huma Require Import HumaDutParcels HumaDutWalkPorts HumaDutRefinement
 HumaDutPtwNextRefRecords HumaDutPtwNextIwalk HumaDutPtwNextLookupRecords HumaDutPtwNextItlb
 HumaDutPtwNextRetire HumaDutWalkNextIqRoute HumaDutWalkNextIqOrigin HumaDutWalkNextMode
 HumaDutWalkNextBareReply HumaDutPtwNextRecords.
Module NormalBank.
Import Sequential.
Definition common old st i x :=
 LdEnable.trap old=false /\ word old 89879=0 /\
 x mod 128<>115 /\ x mod 128<>15 /\
 CsrIrq.arbitration old st /\ LoadDecode.accepted st=true /\
 PhysicalChecker.matching old st i.
Lemma low x : LoadHistory.key x mod 128=x mod 128.
Proof.
 rewrite SeqFetch.key_low. unfold LoadHistory.opcode. rewrite bitSlice_alt by lia.
 unfold bitSlice'. rewrite Z.pow_0_r,Z.div_1_r. reflexivity.
Qed.
Lemma skip x : x mod 128<>115 -> CsrRead.nonwrite x.
Proof.
 rewrite <- low. unfold CsrRead.nonwrite,CsrRead.modifies_only.
 generalize (LoadHistory.key x). intros k N. cbn [In].
 split;[intros [<-|[<-|[]]]|intros [<-|[<-|[<-|[<-|[]]]]]];contradiction (N eq_refl).
Qed.
Section Trace.
Variables (start:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let st:=fst (s (S j)).
Let old:=fst (s j).
Let i:=Slots.slot (env (S j)).
Hypothesis L:DutTrace.legal start env s (S j).
Hypothesis E:Priority.event (env j) (env (S j)) old i.
Hypothesis C:common old st i (fetch env s j i).
Hypothesis main:forall n,(17<=n<=24 \/ 62<=n<=70)%nat -> PhysicalEvent.passes st n.
Lemma details : CsrIrq.arbitration old st /\ LoadDecode.accepted st=true /\ PhysicalChecker.matching old st i.
Proof. exact (proj2 (proj2 (proj2 (proj2 C)))). Qed.
Lemma passive : BankRead.passive st i.
Proof.
 destruct C as (_ & _ & F & _).
 unfold st,i. intro. rewrite (FetchLine.previous _ _ _ _ _ L (proj1 (Slots.on_trace _ _ _ _ L))),
     (instruction _ _ _ _ _ (DutEdge.previous _ _ _ _ L) (proj1 (Slots.on_trace _ _ _ _ L))).
   exact (skip _ F).
Qed.
Lemma quiet : flag old 89879=false.
Proof. destruct C as (_ & F & _). unfold flag. change (word old 89879=0) in F. now rewrite F. Qed.
Theorem bank n : BankRead.checked n -> PhysicalEvent.passes st n.
Proof. exact (Grant.passive _ _ _ _ L (or_intror (or_intror quiet)) passive n). Qed.
Lemma no_csr : ~ (Transactions.possible st i \/ Transactions.drives_csr old st i=true).
Proof.
 intros [[A B]|W];[exact (B (passive A))|].
 unfold Transactions.drives_csr,Grant.access in W. rewrite quiet,!andb_false_r in W. discriminate.
Qed.
Lemma extra n f c : PhysicalCsr.registered n=Some f -> CsrNormalPins.lookup n=Some c ->
 CsrRoute.wiring n f -> (17<=n<=70)%nat -> PhysicalEvent.passes st n.
Proof.
 intros R B W N. destruct details as (Arb & _ & M).
 refine (CsrRoute.on_trace _ _ _ _ _ _ L W N (PhysicalCsr.transfer _ _ _
   (CsrNormalMisaLink.reduce _ _ _ _ L (StoreRetirement.active _ _ _ _ L E) Arb (fun _=>M) n f R _))).
 unfold CsrNormalMisaLink.requirement. fold old st i. rewrite B.
 pose proof (proj1 C) as T. change (LdEnable.trap old=false) in T. rewrite T.
 intro J. contradiction (no_csr J).
Qed.
Theorem privilege : PhysicalEvent.passes st 27.
Proof.
 pose proof (StoreRetirement.active _ _ _ _ L E) as A.
 pose proof (proj1 details) as D.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as B.
 destruct (Frame.at_edge _ _ _ _ P) as [u O].
 destruct C as (T & Z & Op & _).
 assert (F:flag old 89879=false).
 { unfold flag. change (word old 89879=0) in Z. now rewrite Z. }
 assert (N:TrapAgreement.mismatch old=false).
 { unfold TrapAgreement.mismatch,TrapCases.conflict. now rewrite F,andb_false_r. }
 apply orb_false_iff in T as [I J].
 assert (Y:FetchLine.instruction old i mod 128<>115).
 { unfold old,i. rewrite (instruction _ _ _ _ _ P B). exact Op. }
 assert (X:ModeNext.returns old i).
 { pose proof (ModeNextFlush.flush _ _ O i (proj2 (proj2 E))) as G. fold old in G.
   unfold ModeNext.returns. split;split;intro U.
   - rewrite (G (or_introl U)) in F. discriminate.
   - rewrite U in Y. contradiction (Y eq_refl).
   - rewrite (G (or_intror U)) in F. discriminate.
   - rewrite U in Y. contradiction (Y eq_refl). }
 pose proof (proj2 (ModeNext.normal _ _ _ _ L A D I J) X) as R.
 pose proof (ModeStep.transition27 _ _ _ _ L A D N (ModePolicy.reduce _ _ _ _ i L R)) as U.
 exact (CsrRoute.on_trace _ _ _ _ _ _ L pin27 ltac:(lia) (PhysicalCsr.transfer _ _ _ U)).
Qed.

Theorem fences n : (12<=n<=16)%nat -> PhysicalEvent.passes st n.
Proof.
 intro N. destruct details as (_ & Acc & M).
 refine (FenceTrace.check _ _ _ _ L (FenceEntry.contract _ _ _ _ L E M _) n N).
 intros _ _. unfold FenceEntry.layout. cbv zeta. unfold NoWrite.insn. unfold old,i in M.
 rewrite (M (or_intror Acc)), (instruction _ _ _ _ _ (DutEdge.previous _ _ _ _ L) (proj1 (Slots.on_trace _ _ _ _ L))).
 destruct C as (_ & _ & U & V & _). rewrite <- low in U,V.
 fold i. split;[intro J;rewrite J in V;contradiction (V eq_refl)|].
 split;[intro J;rewrite J in V;contradiction (V eq_refl)|].
 intros X _. rewrite (FenceDenied.lower _ X) in U. contradiction (U eq_refl).
Qed.
Theorem grouped n :
 (12<=n<=32 \/ 34<=n<=36 \/ 39<=n<=48 \/ 52<=n<=70)%nat ->
 PhysicalEvent.passes st n.
Proof.
 intro R.
 assert (G:(12<=n<=16)%nat \/ (17<=n<=24 \/ 62<=n<=70)%nat \/ (25<=n<=26)%nat \/ n=27%nat \/ BankRead.checked n \/ In n [39;40;41;45;47;48]%nat)
   by (unfold BankRead.checked;cbn;lia).
 destruct G as [F|[P|[I|[->|[B|X]]]]].
 - exact (fences n F).
 - exact (main n P).
 - exact (PhysicalEvent.trace _ _ _ _ L (fun _=>CsrIrq.event _ _ _ _ L (proj1 details)) n I).
 - exact privilege.
 - exact (bank n B).
 - destruct X as [<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
   + exact (extra 39%nat _ _ eq_refl eq_refl pin39 ltac:(lia)).
   + exact (extra 40%nat _ _ eq_refl eq_refl pin40 ltac:(lia)).
   + exact (extra 41%nat _ _ eq_refl eq_refl pin41 ltac:(lia)).
   + exact (extra 45%nat _ _ eq_refl eq_refl pin45 ltac:(lia)).
   + exact (extra 47%nat _ _ eq_refl eq_refl pin47 ltac:(lia)).
   + exact (extra 48%nat _ _ eq_refl eq_refl pin48 ltac:(lia)).
Qed.
Lemma disabled : flag old 57254=false.
Proof.
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
 apply (Grant.disabled _ _ H). unfold Grant.access. fold old. now rewrite quiet,andb_false_r.
Qed.
Lemma masks :
 (CsrNormalMasks.changed (env j) old=false -> PhysicalEvent.passes st 37) /\
 PhysicalEvent.passes st 38.
Proof.
 pose proof (StoreRetirement.active _ _ _ _ L E) as A.
 pose proof (BankRead.quiet_fetch _ _ _ _ L A passive) as Q.
 destruct (CsrNormalMasks.transitions _ _ _ _ L A) as [X Y]. fold old st i in X,Y.
 split.
 - intro R. refine (CsrRoute.on_trace _ _ _ _ _ _ L pin37 ltac:(lia) (PhysicalCsr.transfer _ _ _ (X _))).
   unfold CsrNormalMasks.check37,CsrNormalMasks.active37,CsrNormalInject.writes,CsrReadonly.write.
   rewrite disabled,R,!(BankRead.off st _ Q). destruct (CsrRoute.terminal st i);discriminate.
 - refine (CsrRoute.on_trace _ _ _ _ _ _ L pin38 ltac:(lia) (PhysicalCsr.transfer _ _ _ (Y _))).
   unfold CsrNormalMasks.check38,CsrNormalMasks.active38,CsrNormalInject.writes,CsrReadonly.write.
   rewrite disabled,!(BankRead.off st _ Q). destruct (CsrRoute.terminal st i);discriminate.
Qed.
Theorem status : PhysicalEvent.passes st 33.
Proof.
 pose proof (StoreRetirement.active _ _ _ _ L E) as A.
 destruct details as (Arb & Acc & _).
 pose proof (BankRead.quiet_fetch _ _ _ _ L A passive Acc) as Q.
 pose proof (LoadFetch.fetch _ _ _ _ L A) as X.
 fold st i in Q,X,Acc. rewrite Acc in X.
 assert (Y:word st 209152 mod 128<>115).
 { rewrite X. unfold st,i. pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as I.
   rewrite (FetchLine.previous _ _ _ _ _ L I),(instruction _ _ _ _ _ (DutEdge.previous _ _ _ _ L) I).
   destruct C as (_ & _ & Op & _). exact Op. }
 assert (M:(0x30200073 =? word st 209152)=false) by (apply Z.eqb_neq;intro Z;rewrite <- Z in Y;contradiction (Y eq_refl)).
 assert (S0:(0x10200073 =? word st 209152)=false) by (apply Z.eqb_neq;intro Z;rewrite <- Z in Y;contradiction (Y eq_refl)).
 refine (CsrRoute.on_trace _ _ _ _ _ _ L pin33 ltac:(lia) (PhysicalCsr.transfer _ _ _
   (CsrNormalFinal.status _ _ _ _ L A Arb (proj1 C) _))).
 change (CsrNormalFinal.check33 old st i).
 unfold CsrNormalFinal.check33,CsrNormalFinal.sensitive,CsrNormalFinal.hit,CsrNormalFinal.ret,
   CsrNormalInject.writes,CsrReadonly.write,ModeEvent.mret,ModeEvent.sret,BankRef.asserted.
 destruct Q as (U & V & W & T & H & G).
 rewrite U,V,W,T,H,G,M,S0,quiet,disabled.
 destruct (CsrRoute.terminal st i),(flag st 209125);discriminate.
Qed.
Theorem priority_range n :
 (12<=n<=70)%nat ->
 (n=37%nat \/ n=51%nat -> CsrRoute.terminal st i=true ->
   CsrNormalMasks.changed (env j) old=false) ->
 PhysicalEvent.passes st n.
Proof.
 intros B H.
 assert (X: n=37%nat \/ n=51%nat -> PhysicalEvent.passes st 37).
 { intro J. destruct (CsrRoute.terminal st i) eqn:T.
   - exact (proj1 masks (H J eq_refl)).
   - pose proof (StoreRetirement.active _ _ _ _ L E) as A.
     pose proof (BankRead.quiet_fetch _ _ _ _ L A passive) as Q.
     pose proof (proj1 (CsrNormalMasks.transitions _ _ _ _ L A)) as Y. fold old st i in Y.
     refine (CsrRoute.on_trace _ _ _ _ _ _ L pin37 ltac:(lia) (PhysicalCsr.transfer _ _ _ (Y _))).
     unfold CsrNormalMasks.check37,CsrNormalMasks.active37.
     rewrite T,!(BankRead.off st _ Q). discriminate. }
 assert (R:n=33%nat \/ n=37%nat \/ n=38%nat \/ n=49%nat \/ n=50%nat \/ n=51%nat \/ 
  (12<=n<=32 \/ 34<=n<=36 \/ 39<=n<=48 \/ 52<=n<=70)%nat) by lia.
 destruct R as [->|[->|[->|[->|[->|[->|R]]]]]].
 - exact status.
 - apply X;auto.
 - exact (proj2 masks).
 - exact (proj1 (CsrAlias.aliases _ _ _ _ 33%nat 49%nat L (or_introl eq_refl)) status).
 - exact (proj1 (CsrAlias.aliases _ _ _ _ 38%nat 50%nat L (or_intror (or_introl eq_refl))) (proj2 masks)).
 - exact (proj1 (CsrAlias.aliases _ _ _ _ 37%nat 51%nat L (or_intror (or_intror (or_introl eq_refl)))) (X (or_intror eq_refl))).
 - exact (grouped n R).
Qed.
Theorem parcels n : (n<2)%nat -> PhysicalEvent.passes st n.
Proof.
 intro P. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 destruct details as (_ & Acc & M).
 pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as I.
 assert (T:source st i HumaDutSlotsBank0.instruction=LoadFetch.raw st i).
 { unfold st,i. rewrite (Capture.previous _ _ _ _ _ _ _ L instruction_ff),
      (FetchLine.previous _ _ _ _ _ L I). exact (M (or_intror Acc)). }
  assert (K : flag st 206619 = true ->
      DutTrace.signal st 362347 1 1 /\ DutTrace.signal st 362349 1 1)
      by exact (fun B => Parcels.compare _ _ _ _ L T).
    destruct n as [|[|n]]; [| |lia].
    + constructor; [|constructor]. intro G. apply (fun B => proj1 (K B)).
      exact (WalkPorts.require _ _ H 362346 0 198 94 334332 197 60 102860 196 21 206623 193 302 206619
        ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
        ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) G).
    + constructor; [|constructor]. intro G. apply (fun B => proj2 (K B)).
      exact (WalkPorts.require _ _ H 362348 2 198 95 334330 197 61 102882 196 21 206623 193 302 206619
        ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
        ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) G).

Qed.
Theorem checker :
 Refinement.translation env s j i ->
 (CsrRoute.terminal st i=true -> CsrNormalMasks.changed (env j) old=false) ->
 PhysicalChecker.checked st.
Proof.
 intros Walk Stable. apply PhysicalChecker.collect. intros n R.
 destruct (lt_dec n 2) as [B|B];[exact (parcels n B)|].
 destruct (lt_dec n 12) as [D|D];[|exact (priority_range n ltac:(lia) (fun _=>Stable))].
 refine (WalkMode.on_event _ _ _ _ L E (proj1 details) _ n ltac:(lia)).
 intro. exact (Refinement.translation_records _ _ _ _ L E Walk).
Qed.
End Trace.
End NormalBank.
