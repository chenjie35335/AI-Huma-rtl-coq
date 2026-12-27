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
From Huma Require Import HumaDutExLoadMaskCore HumaDutExLoadTree HumaDutExLoadSteps HumaDutExLoadOrder
  HumaDutExLoadAudit HumaDutExLoadTimeline HumaDutExLoadLatest HumaDutExLoadLast
  HumaDutExLoadMux HumaDutExLoadPaths HumaDutExLoadResponse HumaDutExLoadPackets
  HumaDutExLoadFinal HumaDutExLoadQueue HumaDutExLoadObserver HumaDutExLoadWidth
  HumaDutExLoadArray HumaDutExLoadValue HumaStore.
From Huma Require Import HumaDutExLoadOrigin HumaDutExLoadResolve HumaDutPipelineLoadPfCheck HumaDutPipelineLoadPfFold HumaDutPipelineLoadPfFlags HumaDutWbRobLanes HumaDutWbRobLoadFire HumaDutWbRobLoadRows HumaDutWbRobRest HumaDutWbRobEdge HumaDutWbRobMask HumaDutWbRobTail0 HumaDutWbRobTail1 HumaDutWbRobTail2 HumaDutWbRobTail3 HumaDutWbRobTail4 HumaDutWbRobTail5 HumaDutWbRobTail6 HumaDutWbRobTail7.
Module PipelineLoadPfPort.
Import ExLoadMux ExLoadSteps ExLoadAudit ExLoadOrigin PipelineLoadPfCheck WbRobRest WbRobLanes.
Definition lane k:=nth (k-6)%nat lanes (Load (L 0 0 0) (L 0 0 0) O).
Definition mask k:=nth (k-6)%nat [89699;89713;89727;89742] 0.
Lemma connected k u:(6<=k<10)%nat -> id(filter_bits u)=mask k ->
 tag u=k /\ select_load u=lane k /\ (id(filter_bits u)<?89756)=true.
Proof.
 intros K X. unfold tag,select_load. rewrite X.
 assert (k=6%nat \/ k=7%nat \/ k=8%nat \/ k=9%nat) as [->|[->|[->| ->]]] by lia;repeat split;reflexivity.
Qed.
Lemma present_lane n k:(n<128)%nat -> (6<=k<10)%nat ->
 exists u,In u (suffix (WbRobEdge.entry n)) /\ id(filter_bits u)=mask k.
Proof.
 intros N K.
 assert (C:forallb (fun r=>forallb (fun g=>existsb (fun u=>id(filter_bits u)=?mask g) (suffix(WbRobEdge.entry r))) (seq 6 4)) (seq 0 128)=true) by (vm_compute;reflexivity).
 pose proof (proj1 (forallb_forall _ _) (proj1 (forallb_forall _ _) C n ltac:(apply in_seq;lia)) k ltac:(apply in_seq;lia)) as T.
 apply existsb_exists in T as (u&I&E). exists u. split;[exact I|now apply Z.eqb_eq].
Qed.
Lemma written d st n k:observed d st -> (n<128)%nat -> (6<=k<10)%nat ->
 PipelineLoadPfFold.all st (suffix (WbRobEdge.entry n)) ->
 flag st (id(pulse (lane k)))=true -> word st (id(address (lane k)))=Z.of_nat n ->
 PipelineLoadPfFlags.fault st k=false.
Proof.
 intros H N K C X Y. destruct (present_lane _ _ N K) as (u&I&E).
 destruct (connected _ _ K E) as [J [A B]].
 pose proof (WbRobLoadRows.member _ _ N I) as W. unfold checked in W. rewrite B in W. destruct W as [D F].
 destruct (WbRobLoadFire.valid u) as [_ [T U]].
 rewrite <-J. apply (C _ I).
 rewrite (ReadRoute.bit_value _ _ _ _ (logical _ _ H _ _ _ _ _ F
     (tap_bit d st H _ _ _ U) (WbRobLoadFire.compare _ _ H _ _ _ D T N))),A,X,Y,Z.eqb_refl. reflexivity.
Qed.
Definition pin_data (r:stage*operation) (z:branch) (k:nat) (a b f g u v:link):=
 let c:=fst(fst z) in let e:=fst(fst(snd(fst z))) in let p:=snd r in
 (6<=k<10)%nat /\
 ExLoadMask.address (selector p)=direct (address (lane k)) 7 /\
 (match act p with Write b=>ExLoadTree.meta b=ExLoadObserver.history(snd z)|_=>False end) /\
 gate (fst r) c a b f g /\
 drives u 1 (VExprUniOp VUniNeg (RV.resize 1 (op b))) /\
 drives (pulse (lane k)) 1 (VExprBinOp VBinBAnd (op a) (op u)) /\
 proper 1 (t (ExLoadResponse.entry e) 185 68) /\
 drives v 1 (VExprCond (op (ld c)) (tap_expr 1 (t (ExLoadResponse.entry e) 185 68)) (RV.lit 1 0)) /\
 forall st,PipelineLoadPfFlags.fault st k=flag st (id v).
Definition binding c:=if id(ld c)=?95512 then (9%nat,(L 53492 510 1174),(L 282513 508 474),(L 176943 513 28),(L 176944 510 1173),(L 57568 510 1172),(L 282515 502 508))
 else if id(ld c)=?95510 then (8%nat,(L 53485 510 1177),(L 282537 508 478),(L 176924 513 30),(L 176925 510 1176),(L 57557 510 1175),(L 282539 502 523))
 else if id(ld c)=?95508 then (7%nat,(L 53477 510 1180),(L 282564 508 482),(L 176905 513 32),(L 176906 510 1179),(L 57546 510 1178),(L 282566 502 538))
 else (6%nat,(L 53470 510 1184),(L 282591 508 486),(L 176887 513 34),(L 176888 510 1182),(L 57535 510 1181),(L 282593 502 553)).
Definition pins r (z:branch):=let ' ((((((k,a),b),f),g),u),v):=binding (fst(fst z)) in pin_data r z k a b f g u v.
Lemma table:Forall2 pins (skipn 8 rows) branches.
Proof. do 4 (apply Forall2_cons;[vm_compute;repeat constructor;discriminate|]). constructor. Qed.
End PipelineLoadPfPort.
