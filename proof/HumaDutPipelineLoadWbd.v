From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutSelect HumaDutBus.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
From Huma Require Import HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutReadRoute.

From Huma Require Import HumaDutStqWrite.
From Huma Require Import HumaDutArbBus HumaDutExLoadResponse.
From Huma Require Import HumaDutExLoadAgSelect HumaDutStq.
From Huma Require Import HumaDutNpcDeepLdIqLsuValid.
From Huma Require Import HumaDutNpcDeepLdIqLsuStage.
From Huma Require Import HumaDutNpcDeepLdIqLsuPairs.

From Huma Require Import HumaDutPipelineWritePriority HumaDutPipelineWriteEvidence HumaDutPipelineWriteMixed HumaDutPipelineWriteLaunch.

From Huma Require Import HumaDutPipelineLoadGroup HumaDutPipelineWriteWinner
 HumaDutPipelineOverlap HumaDutPipelineWriteRows HumaDutPipelineWriteMux
 HumaDutPipelineWriteIndex HumaDutNpcDeepLdIqLsuHasData HumaDutExMulCapture
 HumaDutPipelineLoadRawBypass HumaDutPipelineLoadFallback HumaDutPipelineLoadSample
 HumaDutNpcBankCheck HumaDutNpcDeepLdEval HumaDutResultCheck HumaDutExLoadMux.
Module PipelineLoadWbd.
Import NpcDeepLdIqLsuStage NpcDeepLdIqLsuValid NpcDeepLdIqLsuPairs PipelineWritePriority
 PipelineWriteWinner PipelineLoadRawBypass NpcBankCheck.
Definition port_at q (i:nat):=match i with
 | 14%nat => l0 (path_at q) | 15%nat => l1 (path_at q)
 | 16%nat => l2 (path_at q) | _ => l3 (path_at q) end.
Definition comparators:list Z:=[
 2937388581765;2937321472773;2937254363781;2937187254789;
 2937858343814;2937791234822;2937724125830;2937673794054;
 2938344883079;2938277774087;2938193887879;2938143556103;
 2938781090696;2938730758920;2938680427144;2938630095368;
 2939250852745;2939200520969;2939150189193;2939083080201;
 2939720614794;2939670283018;2939619951242;2939569619466;
 2940190376843;2940123267851;2940072936075;2940005827083;
 2940676916108;2940626584332;2940559475340;2940492366348;
 2941146678157;2941079569165;2941012460173;2940945351181;
 2941616440206;2941566108430;2941498999438;2941431890446;
 2942069425039;2942002316047;2941935207055;2941884875279;
 2942539187088;2942472078096;2942404969104;2942354637328;
 2942992171921;2942925062929;2942874731153;2942824399377;
 2943461933970;2943411602194;2943361270418;2943310938642;
 2943948473235;2943898141459;2943831032467;2943780700691;
 2944418235284;2944351126292;2944300794516;2944233685524;
 2944871220117;2944804111125;2944753779349;2944703447573;
 2945324204950;2945273873174;2945206764182;2945156432406;
 2945793966999;2945726858007;2945659749015;2945609417239;
 2946314060696;2946263728920;2946196619928;2946129510936;
 2946834154393;2946783822617;2946699936409;2946632827417;
 2947270362010;2947220030234;2947152921242;2947102589466;
 2947740124059;2947673015067;2947622683291;2947555574299;
 2948193108892;2948125999900;2948075668124;2948025336348;
 2948662870941;2948595761949;2948528652957;2948461543965;
 2949199741854;2949132632862;2949065523870;2948998414878;
 2949686281119;2949635949343;2949585617567;2949518508575;
 2950139265952;2950072156960;2950021825184;2949954716192;
 2950592250785;2950541919009;2950474810017;2950424478241;
 2951045235618;2950994903842;2950944572066;2950877463074;
 2951531774883;2951464665891;2951397556899;2951330447907;
 2952068645796;2952001536804;2951934427812;2951867318820;
 2952538407845;2952488076069;2952437744293;2952370635301;
 2952991392678;2952941060902;2952873951910;2952823620134;
 2953461154727;2953394045735;2953343713959;2953276604967;
 2953914139560;2953847030568;2953796698792;2953746367016;
 2954400678825;2954333569833;2954283238057;2954216129065;
 2954920772522;2954853663530;2954786554538;2954719445546;
 2955373757355;2955306648363;2955256316587;2955205984811;
 2955826742188;2955776410412;2955709301420;2955658969644;
 2956279727021;2956229395245;2956162286253;2956111954477;
 2956732711854;2956682380078;2956615271086;2956564939310;
 2957252805551;2957185696559;2957118587567;2957051478575;
 2957772899248;2957705790256;2957638681264;2957588349488;
 2958225884081;2958175552305;2958108443313;2958041334321;
 2958695646130;2958628537138;2958578205362;2958511096370;
 2959165408179;2959098299187;2959047967411;2958997635635;
 2959618393012;2959551284020;2959500952244;2959433843252;
 2960138486709;2960071377717;2960004268725;2959937159733;
 2960641803190;2960591471414;2960524362422;2960457253430;
 2961094788023;2961027679031;2960977347255;2960893461047;
 2961547772856;2961497441080;2961430332088;2961380000312;
 2962034312121;2961967203129;2961916871353;2961849762361;
 2962487296954;2962420187962;2962353078970;2962302747194;
 2963007390651;2962940281659;2962873172667;2962806063675;
 2963493929916;2963443598140;2963393266364;2963326157372;
 2963946914749;2963896582973;2963846251197;2963779142205;
 2964416676798;2964349567806;2964299236030;2964232127038;
 2964886438847;2964836107071;2964768998079;2964718666303;
 2965356200896;2965305869120;2965238760128;2965171651136;
 2965876294593;2965809185601;2965742076609;2965674967617;
 2966362833858;2966312502082;2966262170306;2966211838530;
 2966815818691;2966748709699;2966698377923;2966648046147;
 2967335912388;2967268803396;2967184917188;2967117808196].
Definition eqpin q i:=NpcDeepLdEval.cell (nth (4*Z.to_nat q+(17-i)) comparators 0).
Definition cert f q i:=
 let r:=port_at q i in let p:=eqpin q i in
 drive f p 1 (PipelineWritePriority.test q i) &&
 drive f (guard (arm r)) 1 (la (op (act (line i))) (op p)) &&
 drive f (allow r) 1 (la (op (use (line i))) (op (snd (NpcDeepLdIqLsuHasData.path i)))).
Lemma verified:forallb (fun n=>forallb (cert PipelineWritePriority.cache (Z.of_nat n)) (seq 14 4)) (seq 0 64)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque path_at tap eqpin.
Section Run.
Variables (d st:State) (q:Z).
Hypotheses (H:observed d st) (U:routed d st) (Q:0<=q<64).
Lemma pins i:(14<=i<18)%nat -> cert PipelineWritePriority.cache q i=true.
Proof.
 intro I. pose proof (proj1 (forallb_forall _ _) verified (Z.to_nat q) ltac:(apply in_seq;lia)) as X. cbv beta in X. rewrite Z2Nat.id in X by lia. exact (proj1 (forallb_forall _ _) X i ltac:(apply in_seq;lia)).
Qed.
Lemma compare i:(14<=i<18)%nat -> PhysicalGuard.read d st (id (eqpin q i)) (address st i=?q).
Proof.
 intro I. pose proof (pins i I) as V0. unfold cert in V0. rewrite !andb_true_iff in V0. pose proof (drive_ok _ _ _ _ (proj1 (proj1 V0))) as D.
 destruct (payload _ I) as (_&_&W).
 destruct (PhysicalPc.get _ _ H _ _ _ _ W) as [X V].
 set (x:=word st (id (held (line1 i)))) in *. change (0<=q<2^6) in Q.
 unfold address. fold x. apply (compute _ _ H _ _ _ _ _ _ D).
 unfold PipelineWritePriority.test. destruct (q =? 0) eqn:R.
 - apply Z.eqb_eq in R. subst q.
   unfold ev,RV.resize,RV.cast. cbn [evalExpr]. unfold op,node. cbn [evalExpr]. unfold rd in V. rewrite V.
   change (ev d st (RV.resize 1 (RV.lit 1 (Z.b2z (x mod 2^6 =? 0)))) =
     value 1 (Z.b2z (x =? 0))).
   rewrite (Z.mod_small _ _ X). destruct (x=?0);reflexivity.
 - unfold ev,RV.resize,RV.cast. cbn [evalExpr]. unfold op,node. cbn [evalExpr]. unfold rd in V. rewrite V.
   change (ev d st (RV.resize 1 (RV.lit 1 (Z.b2z (x mod 2^6 =? q mod 2^6)))) =
     value 1 (Z.b2z (x =? q))).
   rewrite (Z.mod_small _ _ X),(Z.mod_small _ _ Q). destruct (x =? q);reflexivity.
Qed.

Lemma guarded i:(14<=i<18)%nat -> target st q i=true ->
 flag st (id (guard (arm (port_at q i))))=true.
Proof.
 intros I T. pose proof (pins _ I) as V. unfold cert in V. rewrite !andb_true_iff in V.
 destruct (NpcDeepLdIqLsuValid.checked _ I) as [(_&A&_) _].
 exact (eq_trans (ReadRoute.bit_value _ _ _ _ (logical _ _ H _ _ _ _ _
   (drive_ok _ _ _ _ (proj2 (proj1 V))) (tap_bit _ _ H _ _ _ A) (compare _ I))) T).
Qed.
Lemma selected i:(14<=i<18)%nat -> target st q i=true -> code st i=1 ->
 flag st (id (PipelineOverlap.lane q 0%nat))=true -> PipelineWriteLaunch.wbd st q i.
Proof.
 intros I T C B. unfold target in T. rewrite andb_true_iff,Z.eqb_eq in T. destruct T as [_ X].
 rewrite (PipelineWriteEvidence.location _ _ I) in X. rewrite <- (proj1 (PipelineWriteMixed.aligned _ Q)) in B.
 split;[|exact (conj X B)].
 destruct (NpcDeepLdIqLsuValid.checked i I) as [(G&A&_&_&V&Y&_&P) M]. rewrite <-M.
 pose proof (PipelineWriteMux.decode d st false i H I) as D. unfold PipelineWriteRows.route,PipelineWriteRows.addr in D.
 cbn [ExMulCapture.direct pick offset key] in D.
 assert (X0:id (snd (fst (PipelineWriteIndex.route i)))=PipelineWriteIndex.index i).
 { assert (J:i=14%nat \/ i=15%nat \/ i=16%nat \/ i=17%nat) by lia. destruct J as [->|[->|[->| ->]]];reflexivity. }
 rewrite X0,X,B in D.
 pose proof (ExLoadAgSelect.equal _ _ H (Stq.Pin (id (request (line i))) (ReadZero.page (request (line i))) (idx (request (line i)))) 3 _ _ _ 1
      Y (good_tap _ _ H 3 (t (packet (line i)) 12 9) ltac:(lia) P) ltac:(split;[lia|reflexivity])) as R.
 cbn [Stq.id] in R. rewrite (ReadRoute.bit_value _ _ _ _ (logical _ _ H _ _ _ _ _ V R (tap_bit _ _ H _ _ _ G))),D.
 change ((code st i=?1) && true=true). now rewrite C.
Qed.
Lemma no_data i:(14<=i<18)%nat -> PipelineWriteLaunch.wbd st q i ->
 flag st (id (allow (port_at q i)))=false -> word st (NpcDeepLdIqLsuHasData.status i)=2.
Proof.
 intros I [F _] A. pose proof (pins _ I) as V. unfold cert in V. rewrite !andb_true_iff in V.
 destruct (NpcDeepLdIqLsuValid.checked i I) as [(_&_&_&_&B&_) E].
 pose proof (proj1 (NpcDeepLdIqLsuHasData.verify _ I)) as J.
 pose proof (NpcDeepLdIqLsuHasData.driven _ _ _ H J) as D.
 assert (P:atwidth (snd (NpcDeepLdIqLsuHasData.path i)) 1).
 { unfold NpcDeepLdIqLsuHasData.layout in J. destruct (NpcDeepLdIqLsuHasData.path i) as [[[x y] z] b]. exact (width_of _ _ _ (proj2 (proj2 (proj2 J)))). }
 change (word st (id (snd (NpcDeepLdIqLsuHasData.path i)))=Z.b2z (negb (flag st (NpcDeepLdIqLsuHasData.selected i) && (word st (NpcDeepLdIqLsuHasData.status i)=?2)))) in D.
 rewrite (ReadRoute.bit_value _ _ _ _ (logical _ _ H _ _ _ _ _ (drive_ok _ _ _ _ (proj2 V))
   (tap_bit _ _ H _ _ _ (width_of _ _ _ B)) (tap_bit _ _ H _ _ _ P))),E,F in A.
 unfold flag in A. rewrite D,F in A. destruct (word st (NpcDeepLdIqLsuHasData.status i)=?2) eqn:Z;[now apply Z.eqb_eq|discriminate].
Qed.
Local Notation f:=(ResultCheck.cache PipelineLoadRawBypass.mask).
Lemma silent r a x:layout cached f r a x=true -> flag st (id (en (arm r)))=false ->
 flag st (id (guard (arm r)))=true -> flag st (id (allow r))=false.
Proof.
 unfold layout. cbv zeta. rewrite !andb_true_iff.
 intros [[[[[[[T G] _] V] J] _] E] _] F B.
 apply drive_ok in J,E.
 pose proof (tap_bit _ _ H _ _ _ (width_ok _ _ _ G)) as A. rewrite B in A.
 unfold base in T. rewrite !andb_true_iff in T. cbn [guard en] in T.
 destruct T as [[[[[L _] W] _] M] _]. apply drive_ok in M.
 unfold flag in F. rewrite (ExLoadResponse.conditional _ _ H _ 1 _ _ _ true _ _ ltac:(lia) E A
   (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ J)) (PipelineLoadFallback.prior _ _ H a W)) in F.
 cbn beta iota in F. rewrite (PipelineLoadFallback.pass _ _ H U _ 1 _ _ _ ltac:(lia) V J (width_of _ _ _ M) A) in F.
 rewrite (ExLoadResponse.conditional _ _ H _ 1 _ _ _ _ 1 _ ltac:(lia) M (tap_bit _ _ H _ _ _ (width_ok _ _ _ L))
   ltac:(split;[cbn;lia|reflexivity]) (PipelineLoadFallback.prior _ _ H a W)) in F.
 destruct (flag st (id (allow r)));[discriminate|reflexivity].
Qed.
Lemma inactive i:(14<=i<18)%nat -> PipelineLoadSample.taking st q=false ->
 flag st (id (guard (arm (port_at q i))))=true -> flag st (id (allow (port_at q i)))=false.
Proof.
 intros I F. pose proof (proj1 (forallb_forall _ _) PipelineLoadRawBypass.checked (Z.to_nat q) ltac:(apply in_seq;lia)) as X.
 unfold PipelineLoadRawBypass.test in X. rewrite Z2Nat.id in X by lia. cbv zeta in X.
 rewrite !andb_true_iff in X. destruct X as [[[[[[[[A B0] C] D] E] G] J] Y] Z].
 apply Z.eqb_eq in Y. unfold PipelineLoadSample.taking in F. rewrite <-Y in F.
 pose proof (proj1 (PipelineLoadFallback.bypass _ _ H _ _ _ A F)) as Fa.
 pose proof (proj1 (PipelineLoadFallback.bypass _ _ H _ _ _ B0 Fa)) as Fb.
 pose proof (proj1 (PipelineLoadFallback.bypass _ _ H _ _ _ C Fb)) as Fc.
 pose proof (proj1 (PipelineLoadFallback.outer _ _ H U _ _ _ D Fc)) as Fd.
 pose proof (proj1 (PipelineLoadFallback.outer _ _ H U _ _ _ E Fd)) as Fe.
 pose proof (proj1 (PipelineLoadFallback.outer _ _ H U _ _ _ G Fe)) as Fg.
 assert (L:i=14%nat \/ i=15%nat \/ i=16%nat \/ i=17%nat) by lia.
 destruct L as [->|[->|[->| ->]]];[exact (silent _ _ _ J Fg)|exact (silent _ _ _ G Fe)|exact (silent _ _ _ E Fd)|exact (silent _ _ _ D Fc)].
Qed.
Lemma winner j:(14<=j<18)%nat -> action st q j=1 ->
 exists i,(14<=i<=j)%nat /\ target st q i=true /\ code st i=1.
Proof.
 induction j as [|j IH];intros J A;[lia|].
 rewrite (PipelineWriteWinner.mux d st q H Q _ J) in A.
 destruct (target st q (S j)) eqn:T;[exists (S j);split;[lia|auto]|].
 destruct (Nat.eqb_spec (S j) 14);[discriminate|]. replace (S j-1)%nat with j in A by lia.
 destruct (IH ltac:(lia) A) as (i&I&K). exists i. split;[lia|exact K].
Qed.
End Run.
Definition absent st q:=exists i,(14<=i<18)%nat /\ PipelineWriteLaunch.wbd st q i /\ word st (NpcDeepLdIqLsuHasData.status i)=2.
Theorem port init env s j q:DutTrace.legal init env s j -> 0<=q<64 ->
 PipelineLoadGroup.wbd (fst(s j)) q -> PipelineLoadSample.taking (fst(s j)) q=false -> absent (fst(s j)) q.
Proof.
 intros L Q [B C] F. destruct (ExLoadMux.frame _ _ _ _ L) as (d&H&U).
 assert (A:action (fst(s j)) q 17=1).
 { unfold action. rewrite (proj1 (PipelineWritePriority.wires q 17 Q ltac:(lia))). exact C. }
 destruct (winner d _ q H Q 17%nat ltac:(lia) A) as (i&I&T&Y).
 assert (P:(14<=i<18)%nat) by lia. pose proof (selected d _ _ H Q _ P T Y B) as W.
 exists i. split;[exact P|]. split;[exact W|]. exact (no_data d _ q H Q i P W
   (inactive d _ q H U Q _ P F (guarded d _ q H Q i P T))).
Qed.
End PipelineLoadWbd.
