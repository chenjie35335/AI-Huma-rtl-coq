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
Module PipelineLoadCache.
Import Select StqPack ExLoadPort ExLoadArray PipelineLoadCachePins PipelineLoadExpandPins PipelineLoadShifted.
Local Opaque array bank cache.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Hypothesis U:routed d st.
Variable i:nat.
Hypothesis I:(14<=i<18)%nat.
Let q:=PipelineWriteIndex.response st i.
Lemma reply:0<=q<64 /\ word st (id (meta (cache i)))=item st q.
Proof.
 pose proof (cert _ I) as (E&_&_&B&T&D&C&X&M&Y&G&F&_).
 rewrite E. unfold q,PipelineWriteIndex.response. rewrite <-B.
 destruct (good_tap _ _ H 6 _ ltac:(lia) T) as [A R].
 set (a:=pick st 6 (code (bank i))) in *. change (0<=a<64) in A. split;[exact A|].
 assert (J:ev d st (RV.resize 7 (invert (tap_expr 6 (code (bank i)))))=value 7 (127-a)).
 { unfold ev,invert,join,RV.resize,RV.cast. cbn [evalExpr sfbits]. unfold ev in R. rewrite R.
   assert (K:a=Z.of_nat (Z.to_nat a)) by lia.
   assert (N:(Z.to_nat a<64)%nat) by lia.
   rewrite K. remember (Z.to_nat a) as n. do 64 (destruct n;[reflexivity|]);lia. }
 pose proof (compute _ _ H _ _ _ _ _ _ D J) as Ind.
 destruct (controls d st _ _ A Ind) as [Q [High L]].
 pose proof (compute _ _ H _ _ _ _ _ _ C L) as K.
 pose proof (ExLoadMeta.array_shift _ _ H _ _ A Q) as S0.
 assert (V:0<=item st a<2^185) by (apply Z.mod_pos_bound;lia).
 pose proof (compute _ _ H _ _ _ _ _ _ X S0) as Raw.
 pose proof (mux_value _ _ H _ _ _ _ _ _ _ _ M ltac:(lia) V K Raw (U _ _ _ G)) as Mid.
 pose proof (mux_value _ _ H _ _ _ _ _ _ _ _ Y ltac:(lia) V High Mid (U _ _ _ F)) as Result.
 exact (ExLoadMux.write _ _ H _ _ _ (width_of _ _ _ Y) Result).
Qed.
Lemma fields:
 PipelineLoadExpand.f3 st (cache i)=ExLoadAgUpdate.stored st q /\
 word st (id(arg(cache i)))=PipelineLoadExtract.lane (word st (id(PipelineLoadRawPins.port i))) (word st (LdOwnerRead.ff q 9)).
Proof.
 destruct reply as [Q R]. pose proof (ExLoadArray.fields _ Q) as F.
 unfold layout in F. rewrite !andb_true_iff in F.
 pose proof (cert _ I) as (E&W&O&_&_&_&_&_&_&Y&_&_&D).
 split.
 - unfold PipelineLoadExpand.f3. rewrite R,O.
   exact (field_value _ _ 135 4 3 3 Q ltac:(tauto) ltac:(lia) ltac:(lia)).
 - assert (T:proper 2 (t (meta (cache i)) 185 70)).
   { rewrite E. split;[exact (width_of _ _ _ Y)|]. vm_compute;repeat constructor;discriminate. }
   rewrite (PipelineLoadExpand.shift _ _ _ _ _ _ _ H D
    (PhysicalPc.get _ _ H _ _ _ _ (PipelineLoadRawPins.width _ I))
    (good_tap _ _ H 2 _ ltac:(lia) T)).
   cbn [pick t key offset]. rewrite R,(field_value _ _ 70 9 32 2 Q ltac:(tauto) ltac:(lia) ltac:(lia)).
   unfold PipelineLoadExtract.lane. rewrite bitSlice_alt by lia. unfold bitSlice'. rewrite Z.div_1_r. reflexivity.
Qed.
Theorem decoded op:LoadHistory.loads op=true ->
 ExLoadAgUpdate.stored st q=LoadHistory.funct3 op ->
 word st (id(result(cache i)))=PipelineLoadExtract.extract op
  (PipelineLoadExtract.lane (word st (id(PipelineLoadRawPins.port i))) (word st (LdOwnerRead.ff q 9))).
Proof.
 intros K T. destruct fields as [Y X].
 rewrite (PipelineLoadExpand.operation _ _ _ _ H U (proj2 (PipelineLoadExpand.ports i I))
   ltac:(rewrite (proj1 (proj2 (proj2 (cert _ I))));lia) K (eq_trans Y T)),X. reflexivity.
Qed.
End Circuit.
End PipelineLoadCache.
