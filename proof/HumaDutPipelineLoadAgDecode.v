From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutRetire.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge.

From Huma Require Import HumaDutNpcDeepLdIqFf HumaDutNpcDeepLdSample HumaDutWbRobRetained
 HumaDutGprOpIqPacket HumaDutMatchExtract.
Import WbRobRetained.
From Huma Require Import HumaDutNpcDeepLdIqHistory HumaDutNpcDeepLdIqDispatch HumaDutNpcDeepLdIqTree
 HumaDutNpcDeepLdIqRoute HumaDutStqWrite.
Import NpcDeepLdIqHistory NpcDeepLdSample.

From Huma Require Import HumaDutPipelineLoadAgHistory HumaDutPipelineLoadAgField
 HumaDutPipelineLoadAgLatch HumaDutCsrPathFlow HumaDutCsrPathIqRs1 HumaDutNpcDeepLdIqFf
 HumaDutPipelineAgPacket HumaDutStqFastTypeQPlain HumaDutExLoadAgFinal HumaDutPipelineLoadPaAccept
 HumaDutNpcDeepLdIqOrigin HumaDutExLoadAgUpdate.

From Huma Require Import HumaDutNpcDeepSrcFlow.
From Huma Require Import HumaDutPipelineOccupancy.
Module PipelineLoadAgDecode.
Definition routed env (s:nat->IFF) t m k:=
 exists l,NpcDeepLdIqRoute.owns (fst(s(S t))) m l /\ NpcDeepLdIqHistory.token s t l k /\
 (forall u,(S t<=u<k)%nat -> PipelineOccupancy.running env s u).

Import NpcDeepLdIqOrigin.
Lemma pins m : (m<8)%nat ->
 MatchExtract.seek (NpcDeepLdIqTree.bus m) 75 32 = Some (CsrPathFlow.ren CsrPathFlow.Imm m,0) /\
 MatchExtract.seek (NpcDeepLdIqTree.bus m) 114 3 = Some (CsrPathFlow.ren CsrPathFlow.Fn3 m,0) /\
 MatchExtract.seek (NpcDeepLdIqTree.bus m) 154 7 = Some (CsrPathIqRs1.ren m,0) /\
 MatchExtract.seek (NpcDeepLdIqTree.bus m) 128 1 = Some (NpcDeepSrcFlow.ren NpcDeepSrcFlow.Src m,0).
Proof. intro M. do 8 (destruct m;[repeat split;reflexivity|]);lia. Qed.
Lemma decoded init env s t m z p:
 DutTrace.legal init env s (S t) -> (m<8)%nat ->
 NpcDeepLdIqRoute.owns (fst(s(S t))) m p ->
 PipelineLoadAgHistory.fields z (payload (fst(s(S t))) p) ->
 StqWrite.cut z 75 32=CsrPathFlow.wb CsrPathFlow.Imm (fst(s t)) m /\
 StqWrite.cut z 114 3=CsrPathFlow.wb CsrPathFlow.Fn3 (fst(s t)) m /\
 StqWrite.cut z 151 7=CsrPathIqRs1.wb (fst(s t)) m /\
 StqWrite.cut z 125 1=NpcDeepSrcFlow.wb NpcDeepSrcFlow.Src (fst(s t)) m.
Proof.
 intros L I O [G U]. destruct (Frame.at_edge _ _ _ _ L) as [a A].
 pose proof (U PipelineLoadAgField.Imm) as Imm.
 pose proof (G NpcDeepLdIqFf.F3) as Fn.
 pose proof (U PipelineLoadAgField.Rs) as Rs.
 pose proof (U PipelineLoadAgField.En) as En.
 cbn [PipelineLoadAgField.width PipelineLoadAgField.start NpcDeepLdIqFf.width NpcDeepLdIqFf.start] in Imm,Fn,Rs,En.
 unfold payload in Imm,Fn,Rs,En. rewrite (NpcDeepLdIqOrigin.port _ (proj1 O)),(NpcDeepLdIqRoute.forwarded _ _ A _ _ I O) in Imm,Fn,Rs,En.
 rewrite GprOpIqPacket.low in Imm,Fn by lia. rewrite GprOpIqPacket.high in Rs,En by lia.
 destruct (pins _ I) as (X&Y&Z&E). pose proof (proj1 (NpcDeepLdIqTree.wires _ I)) as W.
 change StqWrite.cut with MatchExtract.cut. rewrite Imm,Fn,Rs,En. change (125+3) with 128. change (151+3) with 154.
 rewrite (NpcDeepLdIqTree.extract _ _ 75 32 _ _ (NpcDeepLdIqTree.well_bus _ I)
    ltac:(lia) ltac:(lia) ltac:(lia) X),
   (NpcDeepLdIqTree.extract _ _ 114 3 _ _ (NpcDeepLdIqTree.well_bus _ I)
    ltac:(lia) ltac:(lia) ltac:(lia) Y),
   (NpcDeepLdIqTree.extract _ _ 154 7 _ _ (NpcDeepLdIqTree.well_bus _ I)
    ltac:(lia) ltac:(lia) ltac:(lia) Z),
   (NpcDeepLdIqTree.extract _ _ 128 1 _ _ (NpcDeepLdIqTree.well_bus _ I)
    ltac:(lia) ltac:(lia) ltac:(lia) E).
 exact (conj (CsrPathFlow.latchR _ _ _ _ _ CsrPathFlow.Imm L I)
   (conj (CsrPathFlow.latchR _ _ _ _ _ CsrPathFlow.Fn3 L I) (conj (CsrPathIqRs1.latchR _ _ _ _ _ L I)
     (NpcDeepSrcFlow.latchR _ _ _ _ _ NpcDeepSrcFlow.Src L I)))).
Qed.
Theorem find init env s t q:DutTrace.legal init env s (S t) -> StqFastTypeQPlain.no_atomic s (S t) ->
 0<=q<64 -> (0<t)%nat -> ExLoadAgUpdate.accepted (fst(s t)) q=true ->
 exists h m i,event env s t q (S h) m /\ routed env s h m (Nat.pred t) /\ (i<4)%nat /\
 iqfire (fst(s(Nat.pred t))) (PipelineAgPacket.lane i)=true /\
 StqWrite.cut (PipelineLoadAgLatch.iq (fst(s(Nat.pred t))) i) 151 7=CsrPathIqRs1.wb (fst(s h)) m /\
 StqWrite.cut (PipelineLoadAgLatch.iq (fst(s(Nat.pred t))) i) 125 1=NpcDeepSrcFlow.wb NpcDeepSrcFlow.Src (fst(s h)) m /\
 PipelineLoadPaAccept.va (fst(s t)) q=(PipelineLoadAgLatch.rs (fst(s(Nat.pred t))) i+
   CsrPathFlow.wb CsrPathFlow.Imm (fst(s h)) m) mod 2^32 /\
 snd(ExLoadAgFinal.source s t q)=CsrPathFlow.wb CsrPathFlow.Fn3 (fst(s h)) m.
Proof.
 destruct t as [|j];[lia|]. intros L0 N Range J0 A0.
 destruct (PipelineLoadAgLatch.source _ _ _ _ _ L0 N Range A0) as (R&i&Xi&F&Q&J&VA&Fn).
 set (r:=PipelineAgPacket.lane i) in *. pose proof (PipelineAgPacket.belongs _ Xi) as I.
 pose proof (DutEdge.previous _ _ _ _ L0) as L.
 assert (K:(0<j)%nat).
 { destruct j;[|lia]. destruct L as (a&b&c&d&_&_&_&_&_&Z0&_). discriminate (Retire.unique _ _ _ _ _ R Z0). }
 destruct (PipelineLoadAgHistory.source _ _ _ _ _ (DutEdge.previous _ _ _ _ L) K I F) as (h&p&T&[P A]&Y&M&Data).
 assert (B:(S(S h)<=j)%nat) by (destruct T as [ix [[B _] _]];exact B).
 destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ (S h) L ltac:(lia))) as [d H].
 destruct (NpcDeepLdIqDispatch.recover _ _ _ H P A) as (m&D&O&U&Fire).
 destruct (decode _ _ _ _ _ H (proj1 D) O M) as [X Z0].

 destruct (decoded _ _ _ _ _ _ _ (prefix _ _ _ _ (S h) L ltac:(lia)) (proj1 D) O (conj M Data)) as [Imm [F3 [Rs En]]].
 exists h,m,i. split.
 2:{ split;[exists p;exact (conj O (conj T Y))|]. split;[exact Xi|]. split;[exact F|]. split;[exact Rs|]. split;[exact En|]. split;[rewrite VA;exact (f_equal (fun x=>(PipelineLoadAgLatch.rs (fst(s j)) i+x) mod 2^32) Imm)|exact (eq_trans Fn F3)]. }
 unfold event. cbn [Nat.pred]. unfold number. rewrite <- U.
 split;[lia|]. exact (conj (conj D Fire) (conj (eq_trans (eq_sym X) Q) (conj (eq_trans (eq_sym Z0) J)
  (conj (conj P A) (conj T (conj Y R)))))).
Qed.
End PipelineLoadAgDecode.
