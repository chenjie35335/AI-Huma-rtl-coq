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

From Huma Require Import HumaDutSequential HumaDutStqFastOrigin HumaDutStqStaOrigin
 HumaDutStqStaWitness HumaDutStqFastCombined HumaDutStqDataVersion HumaDutStqTrace
 HumaDutSqNextReplay HumaDutSqNextPermit HumaDutSqNextGeneration HumaDutMatchRobPath
 HumaDutSqNormal HumaDutMemStep HumaDutUpstream HumaDutStoreBus HumaDutStoreTrace
 HumaDutLdStep HumaDutLdEnable HumaDutLdRefine HumaDutLoadTrace HumaDutSlotsBank2
 HumaDutCapture3 HumaDutSlotsBank3 HumaDutCapture2 HumaDutCapture1 HumaDutSlotsBank1 HumaDutNoWrite HumaDutCommit HumaDutStqFastCode HumaDutStqFastSingle HumaDutStqFastPayload HumaDutStqFastOutputs HumaDutStqFastChecker HumaDutStoreLanes
 HumaDutDestTrace HumaDutStoreDecode HumaDutStoreDecodeData HumaDutLoadAddress HumaStore HumaDutGprNoRd.
From Huma Require Import HumaDutStqDataResolve HumaDutMemStep.
Module StoreRetirement.
Import StqProtocol Sequential.
(* Operand and address history refer to the fetched instruction. The
   stronger write-path alternative retains the original two-bit code. *)
Definition packet env s j i :=
 let old:=fst (s j) in let q:=StqTrace.qid old i in
 let x:=fetch env s j i in let op:=LoadHistory.key x in
 stores op=true /\ MatchRobPath.agreement env s j i /\
 fst (SqNextReplay.selected s j i)=6 /\
 (i=O -> SqNextGeneration.protected s j i) /\
 SqNextPermit.contract s j i /\ StqStaOrigin.address_ok env s j q /\
 StqStaWitness.width_path env s j q x /\
 (StqFastCombined.writer env s j q (bits op) (StqDataVersion.rs2 old j i x) \/
  StqDataResolve.agrees env s j q (bits op) (MemStep.operand (fst(s(S j))) i x)).
Definition normal env s j i :=
 let old:=fst (s j) in let st:=fst (s (S j)) in
 LdEnable.trap old=false /\ word st 208728=0 /\ word st 99521=0 /\
 word old 89879=0 /\ (exists k,MatchSource.provenance_at env s j i=MatchFront.Sent k) /\
 packet env s j i.
Lemma opcode x : stores (LoadHistory.key x)=true -> x mod 128=35 /\ LoadHistory.loads (LoadHistory.key x)=false.
Proof.
 assert (D:LoadHistory.opcode x=x mod 128).
 { unfold LoadHistory.opcode. rewrite bitSlice_alt by lia. unfold bitSlice'. rewrite Z.pow_0_r,Z.div_1_r. reflexivity. }
 rewrite <- D,<- SeqFetch.key_low. unfold stores. rewrite !orb_true_iff,!Z.eqb_eq.
 intros [<-|[<-|<-]];split;reflexivity.
Qed.
Section Report.
Variables (start:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let st:=fst (s (S j)).
Let old:=fst (s j).
Let i:=Slots.slot (env (S j)).
Hypothesis L:DutTrace.legal start env s (S j).
Hypothesis E:Priority.event (env j) (env (S j)) old i.
Hypothesis C:normal env s j i.
Lemma active : PhysicalGuard.active st.
Proof. exact (proj2 (EdgeRetire.active_iff _ _ _ _ L) E). Qed.
Lemma facts : CsrIrq.arbitration old st /\ LoadDecode.accepted st=true /\
 PhysicalChecker.matching old st i /\ Npc.ty old i=6 /\ MatchReplay.dispatched s j i=fetch env s j i.
Proof.
 destruct C as (T & X & Y & F & B & S0 & A & K & _).
 apply orb_false_iff in T as [D N].
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (LdStep.irq d st H active) as G.
 change (word st 208728=0) in X. change (word st 99521=0) in Y.
 assert (R:LoadDecode.accepted st=true).
 { unfold LoadDecode.accepted,flag. rewrite X,(NpcFetch.normal_fetch d st H active X Y). reflexivity. }
 pose proof (proj2 (MatchRobPath.reduction _ _ _ _ L E) A) as M.
 split.
 - unfold CsrIrq.arbitration. rewrite <- G. unfold flag. rewrite X,Y. exact (conj D (fun _=>N)).
 - refine (conj R (conj M (conj (eq_trans (proj1 (SqNextReplay.event _ _ _ _ _ L E)) K) _))).
   exact (proj1 (MatchSource.reduce_match _ _ _ _ L E) M (or_intror R)).
Qed.
Lemma permit : GprOrigin.get (GprOrigin.source s j i) GprOriginCert.Permit<>1.
Proof.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as I.
 destruct C as (_ & _ & _ & _ & _ & Op & _).
 destruct facts as (_ & _ & _ & _ & D).
 apply (GprNoRd.permit _ _ _ _ _ P I). fold i. rewrite D. left. exact (proj1 (opcode _ Op)).
Qed.
Lemma memory : MemStep.contract s j i.
Proof.
 destruct C as (_ & _ & _ & _ & _ & S0 & _ & K & P & Q & A & W & Z).
 pose proof (proj2 (proj2 (proj2 (proj2 facts)))) as R.
 refine (StqFastOrigin.reduce _ _ _ _ i L (proj1 (Slots.on_trace _ _ _ _ L)) E _).
 unfold StqFastOrigin.contract. cbv zeta. rewrite R,K.
 split.
 - split;[exact (eq_sym (proj2 (opcode _ S0)))|discriminate].
 - split;[split;[exact (eq_sym S0)|discriminate]|].
   intro. exact (conj P (conj Q (conj A (conj (or_introl W) Z)))).
Qed.

Theorem priority n :
 (17<=n<=24 \/ 62<=n<=70)%nat -> PhysicalEvent.passes st n.
Proof.
 intro R. destruct facts as (Arb & Acc & M & Ty & D).
 pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as I.
 pose proof (proj1 C) as T.
 pose proof (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 C)))))) as Op.
 pose proof (proj1 (opcode _ Op)) as Code.
 destruct R as [W|W].
 - destruct (Nat.eq_dec n 24) as [->|J].
   + refine (Sequential.property24 _ _ _ _ L _). intro.
     destruct C as (_ & X & Y & F & B & _).
     split;[|exact (noncontrol _ Code)]. refine (conj X (conj Y (conj F (conj _ B)))).
     change (Npc.ctl old i=false). unfold Npc.ctl. now rewrite Ty.
   + destruct (proj1 (MemStep.equivalent _ _ _ _ L active Arb (fun _=>M) T) memory) as [Ld Sq].
     assert (Classes:In n [17;19;20]%nat \/ In n [18;21;22;23]%nat) by (cbn;lia).
     destruct Classes as [P|P].
     * refine (LoadHistory.trace _ _ _ _ L _ n P). intro.
       destruct (LoadTrace.columns st i I) as [X [Y Z]].
       change (LoadHistory.history_ok st i). unfold LoadHistory.history_ok.
       rewrite <- X, <- Y, <- Z, (Capture.previous _ _ _ _ _ _ _ L ld_en_ff),
        (Capture.previous _ _ _ _ _ _ _ L ld_addr_ff), (Capture.previous _ _ _ _ _ _ _ L ld_width_ff).
       exact (LdRefine.on_trace _ _ _ _ L E Arb (fun _=>Ld)).
     * pose proof (SqNormal.refine _ _ _ _ _ L I (proj2 (proj2 E)) T Sq) as U.
       exact (StoreBus.step _ _ _ _ L active (Upstream.store _ _ _ _ L active M Arb (fun _=>U)) n P).
 - refine (GprNoRd.all _ _ _ _ _ L W _). intro. exact (conj (or_introl Code) D).
Qed.

Theorem outputs :
 let q:=StqTrace.qid old i in let x:=fetch env s j i in
 StqTrace.pa old q mod 4096=LoadAddress.va st mod 4096 /\
 StqTrace.func old q=LoadHistory.funct3 x /\ StqTrace.func old q<>3 /\
 StqFastChecker.observed_payload old i (LoadHistory.key x) (MemStep.operand st i x).
Proof.
 intros q x. destruct facts as (Arb & Acc & M & Ty & D).
 pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as I.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 assert (R:NoWrite.insn old i=x).
 { exact (eq_trans (M (or_intror Acc)) (instruction _ _ _ _ i P I)). }
 destruct C as (T & _ & _ & _ & _ & Op & _ & _ & _ & _ & _ & W & Z).
 pose proof (StqFastCode.on_trace _ _ _ _ L active Arb M T memory Ty) as B.
 change (StqStaWitness.width_path env s j q (NoWrite.insn old i) ->
   StqTrace.pa old q mod 4096=LoadAddress.va st mod 4096 /\
   StqTrace.func old q=LoadHistory.funct3 (NoWrite.insn old i) /\ StqTrace.func old q<>3 /\
   StoreLanes.correct (StqTrace.func old q) (StqTrace.pa old q) (StqTrace.operand old q)
    (LoadHistory.key (NoWrite.insn old i)) (MemStep.operand st i (NoWrite.insn old i))) in B.
 rewrite R in B. destruct (B W) as [G [F [N H]]].
 refine (conj G (conj F (conj N _))).
 assert (W0:StqStaWitness.width_path env s j q (NoWrite.insn old i)).
 { now rewrite R. }
 destruct (StqFastPayload.on_trace _ _ _ _ L active Arb M T memory Ty W0)
  as [_ [[_ Al] _]].
 exact (proj2 (StqFastChecker.bridge _ _ _ _ i x _ P I Op W Al) H).
Qed.

Theorem samples :
 let x:=fetch env s j i in let w:=bits (LoadHistory.key x) in
 let q:=StqTrace.qid old i in
 DutTrace.signal st 103987 1 1 /\
 DutTrace.signal st 103992 32 (LoadAddress.address st) /\
 DutTrace.signal st 104019 6 w /\
 DutTrace.signal st 104048 32 (StqTrace.operand old q) /\
 StqTrace.operand old q mod 2^w = StoreDecodeData.rs2 st mod 2^w.
Proof.
 intros x w q. destruct facts as (Arb & Acc & M & Ty & D).
 pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as I.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct C as (T & _ & _ & _ & _ & Op & _).
 assert (K:raw_key st i=LoadHistory.key x).
 { unfold raw_key,st. rewrite (FetchLine.previous _ _ _ _ i L I),(instruction _ _ _ _ i P I). reflexivity. }
 assert (F:fires st i=true).
 { unfold st,i. rewrite (Upstream.store_fire _ _ _ _ L active Arb). change (stores (raw_key st i) && negb (LdEnable.trap (fst (s j)))=true). rewrite K. exact (eq_trans (f_equal2 andb Op (f_equal negb T)) eq_refl). }
 destruct (StqProtocol.fetch _ _ _ _ L active) as [A B]. fold st i in A,B.
 specialize (B F). rewrite K in B. fold w in B. rewrite F in A.
 destruct (proj1 (MemStep.equivalent _ _ _ _ L active Arb (fun _=>M) T) memory) as [_ Sq].
 pose proof (SqNormal.refine _ _ _ _ _ L I (proj2 (proj2 E)) T Sq) as U.
 destruct (Upstream.store _ _ _ _ L active M Arb (fun _=>U)) as [V H].
 destruct (H A) as (PA & W & Val). fold st old i q in V,PA,W,Val.
 destruct (StqFastSingle.captures _ _ _ _ L) as (Addr & Width & Data).
 fold st old i q in Addr,Width,Data.
 rewrite PA in Addr. rewrite W,B in Width. rewrite B in Val.
 refine (conj _ (conj Addr (conj Width (conj Data Val)))).
 pose proof (proj2 (Priority.capture _ _ _ _ L _ _ st_en_checked st_en_ff)) as En.
 change (DutTrace.signal st 103987 1 (prior old i st_en st_en_in)) in En.
 destruct (StqTrace.on_trace _ _ _ _ i P I) as (_ & G & _). fold old in G.
 rewrite G,V,A in En. exact En.
Qed.
Theorem effects :
 DutTrace.signal st 104753 1 0 /\
 DutTrace.signal st 104644 32 ((prior old i pc pc_in + 4) mod 2^32).
Proof.
 pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as I.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 split.
 - pose proof (proj2 (Priority.capture _ _ _ _ L _ _ wen_checked wen_ff)) as W.
   change (DutTrace.signal st 104753 1 (prior old i wen wen_in)) in W.
   unfold old,i in W.
   rewrite (proj2 (DestTrace.on_trace _ _ _ _ _ P (proj1 (proj2 E)) I)),
     (RobMask.on_trace _ _ _ _ _ P I (proj2 (proj2 E))),
     (Sequential.suppressed _ _ _ _ _ L I E permit) in W. exact W.
 - pose proof (proj2 (Priority.capture _ _ _ _ L _ _ nextpc_checked nextpc_ff)) as N.
   change (DutTrace.signal st 104644 32 (prior old i nextpc nextpc_in)) in N.
   destruct C as (_ & _ & _ & F & [k B] & _).
   destruct facts as (_ & _ & _ & Ty & _).
   unfold old,i in N,Ty. rewrite (NpcTrace.on_trace _ _ _ _ _ P I) in N.
   unfold Npc.result,Npc.ctl,Npc.advance,Npc.step,PhysicalPc.branch in N.
   change (word (fst (s j)) 89879=0) in F. rewrite Ty,F,(PclenShared.fixed _ _ _ _ _ _ P I B) in N. exact N.
Qed.
End Report.
End StoreRetirement.
