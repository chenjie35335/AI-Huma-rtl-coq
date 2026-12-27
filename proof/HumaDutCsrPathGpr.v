From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus HumaDutSlots HumaDutEdge.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutCsrPathGroupDone HumaDutCsrPathReadValue HumaDutCsrPathResult
 HumaDutCsrPathPacket HumaDutStatusBits HumaDutGprPacket HumaDutResultPath.
From Huma Require Import HumaDutCsrPathGprRoute HumaDutCsrPathRequest HumaDutCsrPathProgress
 HumaDutCsrPathCompletion HumaDutCsrPathSerialLive HumaDutCsrPathClassHistory HumaDutWbRobRetained
 HumaDutWbRobExclusive HumaDutWbRobGeneration HumaDutWbRobOwned HumaDutWbRobTransition HumaDutWbRob
 HumaDutWbRobNonzero HumaDutWbRobOrdinary HumaDutLdEnable HumaDutPriority HumaDutRobDonePhysical
 HumaDutPrf HumaDutGprOrigin HumaDutGprOriginMatch HumaDutGprOriginCommit HumaDutRobFlags
 HumaDutCsrIrq HumaDutGprAddr HumaDutUValue HumaDutRdLookup HumaDutRdPlan HumaDutLoadHistory
 HumaDutResultRd HumaDutLoadDecode HumaDutChecker HumaDutCsrNormalImmediate HumaDutStoreRetirement
 HumaDutLoadFetch HumaDutCsrPathField HumaDutCsrPathDenied.
From Huma Require Import HumaDutCsrPathMarkAddress.

From Huma Require Import HumaDutCsrPathReadFamily HumaDutCsrPathCommit.
From Huma Require Import HumaDutCsrPathAllow HumaDutCsrPathDstIssue HumaDutSqNextReplay
 HumaDutStqFastTypeLink.
From Huma Require Import HumaDutCsrPathFreeRetire.
From Huma Require Import HumaDutCsrPathSnapInvariant.
From Huma Require Import HumaDutCsrPathRefReach HumaDutCsrPathSnapRepair HumaDutStqFastTypeQPlain.
From Huma Require Import HumaDutCsrPathPendingControl HumaDutNpcDeepTagUnited HumaDutRobDoneHistory.
From Huma Require Import HumaDutFrontRetired.
From Huma Require Import HumaDutCsrPathIqLimitReach.
From Huma Require Import HumaDutCsrPathIqOncePool HumaDutCsrPathIqPtrFinish.
From Huma Require Import HumaDutCsrPathIqPairControl.
Module CsrPathSnapAllow.
Definition allowed env s k n := CsrPathSnapInvariant.allowed env s k n \/
 StqFastTypeQPlain.no_atomic s k.
Lemma clean init env s k n:DutTrace.legal init env s k -> allowed env s k n -> CsrPathFreeRetire.clean env s k n.
Proof.
 intros L G. apply (CsrPathSnapInvariant.clean _ _ _ _ _ L).
 destruct G as [A|N];[exact A|]. pose proof (FrontRetired.pending _ _ _ _ L N) as A.
 right. apply (CsrPathSnapRepair.sufficient _ _ _ _ L N A).
 apply (CsrPathRefReach.sufficient _ _ _ _ L N A).
 right;right. apply (CsrPathIqLimitReach.guards _ _ _ _ L N A).
 exact (CsrPathIqOncePool.separated _ _ _ _ L N A (CsrPathIqPtrFinish.once _ _ _ _ L N A)).
Qed.
End CsrPathSnapAllow.
Module CsrPathGpr.
Import Bus CsrPathReadFamily CsrPathRequest WbRobRetained CsrPathGprRoute.
Definition controls env s k n :=
 forall t m, WbRobGeneration.origin env s k n t m ->
 forall j,(S(S t)<=j<k)%nat -> WbRobTransition.clears s j n ->
 let st:=fst(s j) in
 forall w l r, In (w,(l,r)) WbRob.mapping -> WbRob.enabled st w=true ->
 WbRob.rob_idx st w=Z.of_nat n -> WbRobExclusive.exclusive s j k (WbRob.regtag st w) r.
Definition checked env s k n := controls env s k n \/ CsrPathPendingControl.controls env s k n \/ CsrPathIqPairControl.controls env s k n.
Definition group env s k n :=
 ((~RobHistory.expanded env s k n) \/
  (StqFastTypeQPlain.no_atomic s k)) /\
 forall t m, WbRobGeneration.origin env s k n t m ->
 forall j,(S(S t)<=j<k)%nat -> WbRobTransition.clears s j n -> CsrPathGroupDone.owns (fst(s j)) n.
Lemma grouped init env s k n :
 DutTrace.legal init env s k -> group env s k n -> CsrPathGroupDone.contract env s k n.
Proof.
 intros L [D G]. split;[|exact G]. destruct D as [A|N];[exact A|]. pose proof (FrontRetired.pending _ _ _ _ L N) as A.
 exact (RobHistory.valid_redirect _ _ _ _ (proj1 (NpcDeepTagUnited.shared _ _ _ _ L N A))).
Qed.
Lemma path init env s k i f :
 DutTrace.legal init env s (S k) -> let old:=fst(s k) in let x:=instruction s k old i in
 let n:=RobPhysical.index old i in
 Priority.event (env k) (env (S k)) old i -> LdEnable.trap old=false ->
 candidate x=true -> bitSlice x 20 32=CsrPathReadFamily.address f ->
 GprOrigin.destination (GprOrigin.source s k i) (RobFlags.exceptions old i) (CsrIrq.taken old)<>0 ->
 CsrPathSnapAllow.allowed env s k n -> CsrPathGroupDone.contract env s k n -> protected env s k n f -> checked env s k n ->
 WbRobOrdinary.contract s k i (value_at old f).
Proof.
 intros L old x n E N X Addr Writes Clean G Protect U. pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (CsrPathGroupDone.fires _ _ _ _ _ L E N X G) as F.
 destruct (CsrPathProgress.witnessed _ _ _ _ P F) as (h&V&R).
 destruct (CsrPathSerialLive.trace _ _ _ _ _ _ L E V R) as [K _].
 assert (NZ:Prf.preg old i<>0).
 { refine (CsrPathFreeRetire.nonzero _ _ _ _ _ L E Writes _ (CsrPathSnapAllow.clean _ _ _ _ _ P Clean)).
   intros t m B. exact (proj2 (proj2 (CsrPathClassHistory.decoded _ _ _ _ _ L E K) _ _ B)). }
 pose proof (CsrPathDstIssue.mark _ _ _ Writes) as Mark.
 pose proof (proj1 (proj1 (orb_false_iff _ _) N)) as IRQ.
 destruct (CsrPathGroupDone.system _ _ _ _ _ L E IRQ (proj1 G) X) as (t&m&O&_).
 pose proof (proj1 (CsrPathCompletion.seed _ _ _ _ _ _ _ P O)) as A.
 unfold WbRobOrdinary.contract. cbv zeta. fold old. rewrite (proj2 (Z.eqb_neq _ _) NZ).
 split;[exact IRQ|]. intros a b B.
 destruct (WbRobNonzero.unique _ _ _ _ _ _ _ _ _ P A B) as [<- <-].
 split;[exact (proj2 (CsrPathClassHistory.decoded _ _ _ _ _ L E K) _ _ A)|].
 intros j J C st. destruct (proj2 G t m O j J C) as [T Port].
 split;[contradiction|]. intros w l r I D Q.

 destruct (Port w l r I D Q) as (Map&ALU&MUL).
 destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ j P ltac:(lia))) as [d H].
 destruct (mapped _ _ _ _ _ H I Map) as [Z Val].
 unfold WbRob.enabled in D. rewrite Map in D.
 pose proof (CsrPathCompletion.port _ _ H D ALU MUL) as Live.
 destruct (read _ _ _ _ _ _ _ _ _ L E N X Addr O J (Protect t m O j J C) Live Mark)
    as (Run&Noflush&En&Dest&Data).
 destruct (CsrPathAllow.packet _ _ H _ Z Run Noflush Live ALU MUL) as (Al&Wr&Tag).

 destruct (WbRobNonzero.allocated_tag _ _ _ _ _ L E NZ) as (u&p&_&Owner&Y&Same).
 destruct (Owner _ _ A) as [-> ->].
 pose proof (eq_trans Tag Dest) as TD.
 refine (conj Al (conj (eq_trans Wr En) (conj TD (conj _ _)))).
 { destruct U as [U|U].
   - refine (U t m O j J C w l r I _ Q). unfold WbRob.enabled. now rewrite Map.
   - fold st in TD. rewrite TD. apply (CsrPathIqPairControl.exclusive _ _ _ _ _ _ _ _ _ _ _ (WbRobOwned.rename s t m) L E K O J C
        (proj2 G t m O j J C) U I Map);[rewrite <-Y;exact NZ|exact Same]. }
 assert (NN:StatusBits.field (word (fst(s j)) 53201) 146 7<>0)
   by (rewrite (CsrPathResult.tag _ _ H Live ALU MUL),Dest,<-Y;exact NZ).
 exact (eq_trans Val (eq_trans (CsrPathResult.value_out _ _ H Live ALU MUL NN) Data)).
Qed.
Local Opaque RdPlan.rows RdLookup.lookup. 
Lemma rd st x p f :
 LoadHistory.opcode x=115 -> GprAddr.rd st x<>0 ->
 bitSlice (word st 74574) 0 32=f -> UValue.write st x p=Some f.
Proof.
 intros O R Y. unfold LoadHistory.opcode in O. rewrite bitSlice_alt in O by lia.
 unfold bitSlice' in O. rewrite Z.pow_0_r,Z.div_1_r in O. change (x mod 128=115) in O.
 unfold UValue.write. rewrite O. change (option_map (ResultPath.payload st) (RdLookup.source st x)=Some f).
 unfold GprAddr.rd in R. destruct (ResultRd.trapped st);[contradiction|].
 destruct (LoadDecode.accepted st);[|contradiction]. destruct (RdLookup.source st x) as [d|] eqn:Q;[|contradiction].
 unfold RdLookup.source in Q.
 pose proof (CsrPathReadValue.route st x RdPlan.rows CsrPathReadValue.verified O d Q) as P.
 cbn [option_map]. now rewrite P,Y.
Qed.
Definition contract env (s:nat->IFF) k i :=
 let old:=fst(s k) in let st:=fst(s(S k)) in let x:=instruction s k old i in
 let n:=RobPhysical.index old i in let r:=GprAddr.rd st x in
 LdEnable.trap old=false /\ ((RobFlags.kind old i=7 /\ r=0) \/ candidate x=true /\
 group env s k n /\
 (r<>0 -> CsrPathSnapAllow.allowed env s k n /\ checked env s k n /\ CsrPathPacket.width s k /\
          exists f,bitSlice x 20 32=CsrPathReadFamily.address f /\ CsrPathReadFamily.compatible s k f /\ protected env s k n f)).
Theorem reduce init env s k :
 DutTrace.legal init env s (S k) -> let old:=fst(s k) in let st:=fst(s(S k)) in
 let i:=Slots.slot (env(S k)) in
 Priority.event (env k) (env (S k)) old i -> CsrIrq.arbitration old st ->
 (CsrIrq.taken old=false -> PhysicalChecker.matching old st i) ->
 contract env s k i -> GprPacket.contract env s k i.
Proof.
 intros L old st i E C M [N [[K R]|(X&G&A)]].
 { destruct (RobPhysical.event _ _ _ _ _ L E) as [I _].
   pose proof (DutEdge.previous _ _ _ _ L) as P.
   assert (Z:GprOrigin.source s k i<>0).
   { assert (B:StqFastTypeLink.kind (GprOrigin.source s k i)=7).
     { pose proof (proj1 (proj2 (SqNextReplay.event _ _ _ _ _ L E))) as U.
       destruct k as [|k];[exfalso;exact (CsrPathCommit.positive _ _ _ _ L E eq_refl)|].
       rewrite <- (StqFastTypeLink.selected _ _ _ _ _ P I),<- U. exact K. }
     intro W. rewrite W in B. discriminate. }
   pose proof (CsrPathMarkAddress.effect _ _ _ _ L E C M N K) as D.
   pose proof (GprOriginCommit.dispatched _ _ _ _ _ L I E (or_introl Z)) as V.
   change (instruction s k old i=GprOriginMatch.insn (GprOrigin.source s k i)) in V.
   unfold GprPacket.contract. cbv zeta. rewrite <-V.
   exact (conj (proj1 (proj1 (orb_false_iff _ _) N)) (conj (or_introl Z) (conj D (fun W=>False_rect _ (W R))))). }
 apply (grouped _ _ _ _ _ (DutEdge.previous _ _ _ _ L)) in G.
 pose proof (CsrPathMarkAddress.address _ _ _ _ L E C M N X G) as D.
 pose proof (proj1 (proj1 (orb_false_iff _ _) N)) as IRQ.
 destruct (RobPhysical.event _ _ _ _ _ L E) as [I _].
 pose proof (GprOriginCommit.dispatched _ _ _ _ _ L I E (or_intror (proj1 G))) as Z.
 set (x:=instruction s k old i) in *.
 change (x=GprOriginMatch.insn (GprOrigin.source s k i)) in Z.
 unfold GprPacket.contract. cbv zeta. rewrite <-Z.
 refine (conj IRQ (conj (or_intror (proj1 G)) (conj D _))).
 intro R. destruct (A R) as (Clean&U&Width&f&Addr&Align&Protect).
 assert (Writes:GprOrigin.destination (GprOrigin.source s k i) (RobFlags.exceptions old i) (CsrIrq.taken old)<>0).
 { intro Y. exact (R (eq_trans (eq_sym D) Y)). }
 exists (value_at old f). split;[|exact (path _ _ _ _ _ _ L E N X Addr Writes Clean G Protect U)].
 destruct (Frame.at_edge _ _ _ _ L) as [d H]. fold st in H.
 pose proof (StoreRetirement.active _ _ _ _ L E) as Active.
 pose proof (proj1 (CsrPathDenied.normal _ _ H _ Active C N)) as Acc.
 pose proof (LoadFetch.fetch _ _ _ _ L Active) as Fetch. fold st i in Fetch.
 pose proof (CsrPathRequest.retired _ _ _ _ L Active C M Acc) as Origin. fold old st i x in Origin.
 rewrite Acc,Origin in Fetch.
 fold old x in X,Addr.
 assert (B:word st 216475=CsrPathReadFamily.address f).
 { pose proof (proj1 (code x) X) as K. rewrite <- Fetch in K.
   rewrite (CsrPathField.address _ _ H K Active Acc), Fetch. exact Addr. }
 apply rd;[exact (proj1 (CsrNormalImmediate.instruction x (proj1 (code x) X)))|exact R|].
 exact (CsrPathReadFamily.sample _ _ _ _ f L (CsrPathCommit.positive _ _ _ _ L E)
   (CsrPathPacket.selected_width _ _ _ _ L Active Width) B Align).
Qed.
End CsrPathGpr.
