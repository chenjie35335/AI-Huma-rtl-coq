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
From Huma Require Import HumaDutEdge HumaDutReadZero HumaDutPrfBank HumaDutPrfPort HumaDutDest.
From Huma Require Import HumaDutPrf HumaDutReadBank HumaDutEdgeRetire HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutPrfEdge HumaDutPrfUpdate HumaDutPrfHistory HumaDutPrfWriter HumaDutReadRoute.
Import PrfEdge.
From Huma Require Import HumaDutArb.
Import Arb.
From Huma Require Import HumaDutArbSources HumaDutArbLatch HumaDutArbKill HumaDutArbVectors HumaDutArbBus.
Import ArbSources.
From Huma Require Import HumaDutExLoadMux.
Import ExLoadMux.
From Huma Require Import HumaDutExLoadPort HumaStore.
From Huma Require Import HumaDutPipelineLoadExtract HumaDutPtwNextQuery HumaDutExLoadResponse HumaDutRobFlags.
From Huma Require Import HumaDutPipelineLoadExtend HumaDutPipelineWriteParkPins HumaDutNpcBankCheck HumaDutLoadHistory.
From Huma Require Import HumaDutPipelineLoadShifted.
From Huma Require Import HumaDutPipelineLoadExpandPins.
From Huma Require Import HumaDutPipelineLoadExpand HumaDutExLoadArray HumaDutExLoadMeta
 HumaDutPipelineWriteIndex HumaDutPipelineLoadRawPins HumaDutStqPack.
From Huma Require Import HumaDutPipelineLoadCachePins HumaDutLdOwnerRead HumaDutExLoadAgUpdate.
From Huma Require Import HumaDutCapture HumaDutExMulCapture HumaDutPipelineLoadCache
 HumaDutNpcDeepLdIqLsuStage HumaDutNpcDeepLdIqLsuHasData HumaDutNpcDeepLdIqLsuPort HumaDutExLoadQueue
 HumaDutPipelineLoadEqual.
From Huma Require Import HumaDutPipelineLoadWordPins HumaDutPipelineLoadWordBank
 HumaDutResultCheck HumaDutPtwNextDrobStep.
From Huma Require Import HumaDutPipelineLoadRawClock HumaDutNpcDeepLdEval HumaDutNpcDeepLdIqLsuDataPins.
From Huma Require Import HumaDutPipelineLoadRawBypass HumaDutPipelineLoadSample.
Module PipelineLoadFallback.
Import NpcBankCheck ReadZero PipelineLoadRawBypass.
Section Path.
Variables d st:State.
Hypotheses (H:observed d st) (R:routed d st).
Local Notation f:=(ResultCheck.cache mask).
Definition off (a:option link):=match a with Some l=>flag st (id l)=false|None=>True end.
Definition v (a:option link):=match a with Some l=>word st (id l)|None=>0 end.
Lemma inactive a: (v a=?1)=false -> off a.
Proof. destruct a;[exact (fun z=>z)|intros;exact I]. Qed.
Lemma prior a:width f a=true -> Select.good d st 1 (prev a) (v a).
Proof.
 destruct a as [l|];[intro W;exact (PhysicalPc.get _ _ H _ _ _ _ (width_ok _ _ _ W))|].
 intros _. split;[cbn;lia|reflexivity].
Qed.
Lemma bypass b a x:base f b a x=true -> flag st (id (en b))=false ->
 off a /\ word st (id (outp b))=word st (id x).
Proof.
 unfold base. rewrite !andb_true_iff. intros [[[[[G D] W] Y] E] C] F.
 pose proof (tap_bit _ _ H _ _ _ (width_ok _ _ _ G)) as A.
 assert (U:Select.good d st 1 (RV.lit 1 1) 1) by (split;[cbn;lia|reflexivity]).
 unfold flag in F. rewrite (ExLoadResponse.conditional _ _ H _ 1 _ _ _ _ _ _ ltac:(lia) (drive_ok _ _ _ _ E) A U (prior a W)) in F.
 rewrite (ExLoadResponse.conditional _ _ H _ 32 _ _ _ _ _ _ ltac:(lia) (drive_ok _ _ _ _ C) A
   (PhysicalPc.get _ _ H _ _ _ _ (width_ok _ _ _ D)) (PhysicalPc.get _ _ H _ _ _ _ (width_ok _ _ _ Y))).
 destruct (flag st (id (guard b)));[discriminate|]. split;[exact (inactive _ F)|reflexivity].
Qed.
Lemma pass l w g t u:0<w -> cached u=true ->
 drives l w (VExprCond (op g) (op t) (op u)) -> atwidth t w ->
 PhysicalGuard.read d st (id g) true -> word st (id l)=word st (id t).
Proof.
 intros W U A B G. unfold cached in U. rewrite NpcDeepLdIqLsuDataPins.byinput_ok in U.
 destruct (R _ _ _ (input_ok _ U)) as [a D].
 destruct (PhysicalPc.get _ _ H _ _ _ _ B) as [X Y].
 apply (ExLoadMux.write _ _ H _ _ _ (width_of _ _ _ A)).
 apply (compute _ _ H _ _ _ _ _ _ A). apply Pack.resize_same;[exact W|exact X|].
 unfold ev,op,node. cbn [evalExpr]. unfold PhysicalGuard.read in G. unfold rd in D,Y.
 rewrite D,G,Y. reflexivity.
Qed.
Lemma outer r a x:layout cached f r a x=true ->
 flag st (id (en (arm r)))=false -> off a /\ word st (id (outp (arm r)))=word st (id x).
Proof.
 unfold layout. cbv zeta. rewrite !andb_true_iff.
 intros [[[[[[[T G] U] V] J] K] E] D] F.
 apply drive_ok in J,K,E,D.
 pose proof (tap_bit _ _ H _ _ _ (width_ok _ _ _ G)) as A.
 pose proof T as TC. unfold base in TC. rewrite !andb_true_iff in TC.
 destruct TC as [[[[[_ _] W] Y] M] N]. apply drive_ok in M,N.
 unfold flag in F. rewrite (ExLoadResponse.conditional _ _ H _ 1 _ _ _ _ _ _ ltac:(lia) E A
   (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ J)) (prior a W)) in F.
 rewrite (ExLoadResponse.conditional _ _ H _ 32 _ _ _ _ _ _ ltac:(lia) D A
   (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ K)) (PhysicalPc.get _ _ H _ _ _ _ (width_ok _ _ _ Y))).
 destruct (flag st (id (guard (arm r))));[|split;[exact (inactive _ F)|reflexivity]].
 rewrite (pass _ 1 _ _ _ ltac:(lia) V J (width_of _ _ _ M) A) in F.
 rewrite (pass _ 32 _ _ _ ltac:(lia) U K (width_of _ _ _ N) A).
 exact (bypass _ _ _ T F).
Qed.
Lemma fallback q:0<=q<64 -> PipelineLoadSample.taking st q=false ->
 PipelineLoadWordBank.read st q=PipelineLoadSample.retained st q.
Proof.
 intros Q F. pose proof (proj1 (forallb_forall _ _) checked (Z.to_nat q) ltac:(apply in_seq;lia)) as X.
 unfold test in X. rewrite Z2Nat.id in X by lia. cbv zeta in X.
 rewrite !andb_true_iff in X.
 destruct X as [[[[[[[[A B0] C] D] E] G] J] Y] Z].
 apply Z.eqb_eq in Y,Z. unfold PipelineLoadSample.taking in F. rewrite <-Y in F.
 rewrite (PipelineLoadWordPins.value _ _ Q),<-Z.
 destruct (bypass _ _ _ A F) as [Fa ->].
 destruct (bypass _ _ _ B0 Fa) as [Fb ->].
 destruct (bypass _ _ _ C Fb) as [Fc ->].
 destruct (outer _ _ _ D Fc) as [Fd ->].
 destruct (outer _ _ _ E Fd) as [Fe ->].
 destruct (outer _ _ _ G Fe) as [Fg ->].
 exact (proj2 (outer _ _ _ J Fg)).
Qed.
End Path.
Theorem read init env s p q:DutTrace.legal init env s (S p) -> 0<=q<64 ->
 PipelineLoadSample.taking (fst(s(S p))) q=false ->
 PipelineLoadSample.taking (fst(s p)) q=true ->
 PipelineLoadSample.erased (fst(s p)) q=false ->
 PipelineLoadWordBank.read (fst(s(S p))) q=PipelineLoadWordBank.read (fst(s p)) q.
Proof.
 intros L Q A B0 C. destruct (ExLoadMux.frame _ _ _ _ L) as [d [H R]].
 rewrite (fallback _ _ H R q Q A),(PipelineLoadSample.clock _ _ _ _ q L Q).
 now rewrite B0,C.
Qed.
End PipelineLoadFallback.
