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
From Huma Require Import HumaDutPipelineLoadPfPort HumaDutNpcDeepPartSource HumaDutPipelineLoadAgStay.
Module PipelineLoadPfClaim.
Import ExLoadMux ExLoadSteps ExLoadAudit ExLoadOrigin WbRobLanes.
Definition busy c:=if id(ld c)=?95512 then L 53491 508 477 else
 if id(ld c)=?95510 then L 53483 508 481 else if id(ld c)=?95508 then L 53476 508 485 else L 53469 508 525.
Definition plug (r:stage*operation) (l:load) c a b f g u:=
 ExLoadMask.address (selector (snd r))=direct (address l) 7 /\
 id(address l)=id(ExLoadMux.out(rob c)) /\
 gate (fst r) c a b f g /\
 atwidth (ExLoadMux.valid c) 1 /\ atwidth (busy c) 1 /\
 drives a 1 (la (op (ExLoadMux.valid c)) (op(busy c))) /\
 drives u 1 (VExprUniOp VUniNeg (RV.resize 1 (op b))) /\
 drives (pulse l) 1 (VExprBinOp VBinBAnd (op a) (op u)).
Definition pair r (v:load*channel):=
 let ' ((((((k,a),b),f),g),u),_):=PipelineLoadPfPort.binding (snd v) in plug r (fst v) (snd v) a b f g u.
Definition bus:=List.combine (rev lanes) ExLoadPaths.channels.
Lemma table:Forall2 pair (skipn 8 rows) bus.
Proof. do 4 (apply Forall2_cons;[vm_compute;repeat constructor;discriminate|]). constructor. Qed.
Lemma lanes_exact:map fst bus=rev lanes. Proof. reflexivity. Qed.
Local Opaque rows ExLoadOrder.stages operations lanes ExLoadPaths.channels.
Lemma connected l:In l lanes -> exists x p c,In (x,p) rows /\ In c ExLoadPaths.channels /\
 exists a b f g u, plug (x,p) l c a b f g u.
Proof.
 intro I. apply in_rev in I.
 assert (J:In l (map fst bus)).
 { rewrite lanes_exact;exact I. }
 apply in_map_iff in J as [[w c] [Eq J]]. cbn [fst] in Eq. subst w.
 assert (K:exists r, In r (skipn 8 rows) /\ pair r (l,c)).
 { pose proof table as T. revert J. induction T as [|x y xs ys P T IH];[contradiction|].
   intros [->|S0];[exists x;split;[now left|exact P]|].
   destruct (IH S0) as (r&B&D). exists r. split;[now right|exact D]. }
 destruct K as [[x p] [R E]]. exists x,p,c. split.
 - rewrite <- (firstn_skipn 8 rows). apply in_app_iff. now right.
 - split;[exact (in_combine_r _ _ _ _ J)|]. unfold pair in E.
   cbn [fst snd] in E. destruct (PipelineLoadPfPort.binding c) as [[[[[[k a] b] f] g] u] v].
   exists a,b,f,g,u. exact E.
Qed.
Lemma selected d st x p l c a b f g u:
 observed d st -> plug (x,p) l c a b f g u -> flag st (id(pulse l))=true ->
 flag st (id(ExLoadMux.valid c))=true /\ (flag st (id(ld c))=true -> flag st (id(trigger x))=true).
Proof.
 intros H (_&_&(I&F&L&A&B&T)&V&W&D&U&J) X.
 pose proof (tap_bit d st H _ _ _ I) as R.
 pose proof (tap_bit d st H _ _ _ F) as S0.
 pose proof (logical d st H _ _ _ _ _ D (tap_bit _ _ H _ _ _ V) (tap_bit _ _ H _ _ _ W)) as M.
 pose proof (logical _ _ H _ _ _ _ _ A R (tap_bit _ _ H _ _ _ L)) as Z.
 pose proof (ArbKill.invert _ _ H _ _ _ _ _ B S0) as E.
 pose proof (logical _ _ H _ _ _ _ _ T Z E) as Out.
 assert (Y:PhysicalGuard.read d st (id u) (negb(flag st (id b)))).
 { apply (compute d st H _ _ _ _ _ _ U). unfold ev,RV.resize,RV.cast,op,node. cbn [evalExpr].
   unfold PhysicalGuard.read in S0. rewrite S0. destruct (flag st (id b));reflexivity. }
 rewrite (ReadRoute.bit_value _ _ _ _ (gate_and d st H _ _ _ _ _ _ _ J R Y)),andb_true_iff in X.
 destruct X as [X O]. split.
 - rewrite (ReadRoute.bit_value _ _ _ _ M) in X. exact (proj1(andb_prop _ _ X)).
 - intros G. cbn [fst] in Out. rewrite (ReadRoute.bit_value _ _ _ _ Out),X,O,G. reflexivity.
Qed.
Theorem winner init env s j n:
 DutTrace.legal init env s j -> ~NpcDeepPartSource.read_sc (fst(s j)) n ->
 WbRobLoadFire.claims (fst(s j)) n ->
 ExLoadLast.winner (fst(s j)) (Z.of_nat n)<>None.
Proof.
 intros L No (l&I&F&W).
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 destruct (connected _ I) as (x&p&c&R&C&a&b&f&g&u&P).
 destruct (selected _ _ _ _ _ _ _ _ _ _ _ H P F) as [V D].
 intros M. apply (PipelineLoadAgStay.skipped _ _ _ _ _ _ M R).
 - apply D. destruct (flag (fst(s j)) (id(ld c))) eqn:Y;[reflexivity|].
   exfalso. apply No. exists c.
   destruct (proj1 (Forall_forall _ _) (ExLoadPaths.on_trace _ _ _ _ L) _ C) as (A&_&_&_&_&Q).
   rewrite (proj1 (proj2 P)),Q in W. rewrite A in V. unfold active in V. unfold select in W.
   rewrite Y in V,W. cbn [orb] in V. rewrite V in W. auto.
 - unfold ExLoadMask.target. pose proof (proj1 P) as Addr. cbn [snd] in Addr. rewrite Addr. exact W.
Qed.
End PipelineLoadPfClaim.
