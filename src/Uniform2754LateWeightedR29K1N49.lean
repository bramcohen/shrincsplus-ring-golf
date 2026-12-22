import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R29K1N49

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,49,29⟩
def factors := Factors.ofNum 4932 8418 5500

private def p29 : Recipe := ⟨0,65537,0xd3014856b0e6bd3000000000000000000000000000000000000d5014856b0e6bd3000000000000000000000000000000000000d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd3000000000000000000000000000000000000d508616595281ac000000000000000000000000000000000000d708616595281ac000000000000000000000000000000000000d908616595281ac00d14a79befa7221800d108616595281ac00d34a79befa7221800d308616595281ac00d54a79befa7221800d508616595281ac00d74a79befa7221800d708616595281ac00d94a79befa7221800d908616595281ac00db4a79befa7221800d9014856b0e6bd3⟩
private def g29 := p29.grid factors row 29 Table.last
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) (Suffix.last _ _) ck29

private def p28 : Recipe := ⟨282,65538,0xd72b481e8481b9300d707923bd68734a00d78f6e3314b49d900d75fda92aadaf2500d90a1c0f4857ff700d7d2749fe70788f00d961148f21b051b00d930adbcb56c02e00d9c84c7c0d7f78400d96b47a0673666200d9bf708ab06492700d3438f9914fdfa9⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨221,65538,0xd9277f94d05293800d9298fc628c89ac00d92aeaad0b593e000d7ecf216f91224100d9013e62d48928600d907617b4008f1900d356c5698bb995f00d57a94de115b6ea00d5eb098f767a36400dd2c24a2ffd61cc00d913c7c59b170e800dd4547ca800ccb700d928d2810c28e5800dd51f1b5c1ee55e00d92bd704948f71000dd43774cfa8d0f300d90b467136e006600dbea0393170896e00d717ee3d735e54200d7535116b4b025900cdeb80e132c192300d927b2ca4c0900b00d929c2fba47f07e00d92b1de2870fab200d7ed5491a61f72f00d9016fa02b0fcfd00d90792b8968f99000d357f4851cffe3700d57b2c6bd9fe95600d5eba11d3f1d5cf00db54947aeeafc3f00d913f41d714fb1300db71a1b50a6671800d929033aadb08ec00db80ab8fc0bfa7a00d92c0a3a1045de200db71320b0f9480b00d90b77ae8d66add00db177ac778880d800d7183a0457afe7800d56e64632642c4200cded70d89d5fb88⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨235,69399,0xd78526bc9c4ddaa00d788f628afd496c0000000000000000000d5dff1515f5811600d5fae331264868d0000000000000000000d13091c4f00a18a00d314099dfe88e3e00dd3672b2549a58600d90f7629178325d00dd1d2b91ee7ed9000d7eab4da6bf1ecd00dbe594fd21af41400d78b932164d695800db6c44a2137484200d70630b1b0b38ae00d992430d9ef3aa900d377294585d60e900d352c545f00518000cb23492a336e0a70000000000000000000d78524cc2e1011b00d788f4cfd5891360000000000000000000d5de766933016af00d5f96c3b8d65dac0000000000000000000d12351b347022d300d30d80ec5a4012d00db63d068c6759b400d90fc2dd2c5318700db47dfb0e278aaf00d7eb1c0e6e8662600db1801d252da59100d78b922fcf697a300d9a5fb089ca143500d7057677877ed4300d7d312fd61231dd00d370aedcbefff0200d17f53f411e7d0d00c9ed1fde58bfeae⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨222,77050,0xd573a5df15a1490000000000000000000000000000000000000d38a85677a740f1000000000000000000000000000000000000cf173a8455ee8dd00db8e72c3ec0541e00d74fc8aa71f7b1900db47bc23196833a00d70e0f0c11135ec00d9ea25c9ea466f300d5777861ef529f000d93c60c6eef40bd00d3a066d89814cb300d720dc300ec83ce00cfbf9025fc788b300cfa8f27ed139d2600c73ee31982c37d4000000000000000000000000000000000000d5710fef9c1fb71000000000000000000000000000000000000d383a29c784b2be000000000000000000000000000000000000cdfe8d366fc87f900d9cbeaabf1d719400d74f6f933a943ca00d97bdfdf5cca68400d70d46265fca25700d91d0c460e9fd0e00d574e28ca803bcd00d771f243c54371200d3997bd4ff1165100d5532e21f9ba3a500cfa676dacd2e8a800cde8006bca3448a00c70a62ec59b3225⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨345,82705,0xd7b959535a0de0a00d53577444fe382b00d75301aec225a4b00d3ca732a1d25b4b00d5d1ee5bdfa66c100d31cdedb7db71f100d50ff03d9f2a21600d10e1ae985d639e00d1adc8973d0052800cb9f5b7a43c9c3c00cb0cfd7aa23a20900c30030237fb7fe9⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨462,87118,0xcf671c5e97bdc5f00cf7130f6a7fae8600cf77cfd2e65833500cbfb7f67db414b000cd23f18185502cf00cd39b4c3c687e8900c52b2382e4ee04800c77cda1f7b255c700c7fd6dc8e957b0900d72a19f0ddfe6f800d1ded09ff30561200d5acc4d7be8ba2800d14d516f76be16a00d50ef23c2cfb7ec00cf7c5285543b87900d31a4fe3baa75ac00cd478415f7b630400cf76de12cdf0b4d00c9260f38ce6895800c7702c2396149f800bf2404746b59e2f00cf6a382fd68eac400cf744cc7e6cbceb00cf7aeba4252919a00cd00dad35a27e1b00cd270ca0f1d769300cd3ccfe3330f24b60c54007a1b77585a00c78421a172cb8af00c9025aa5707eef800d701f94d2b9f42100d1e250b8b61317600d575289b19829ed00d14fcd8ef06c7a600d3d9d0de224bb6d00cf7f6e56930c6de00d1f211c4afe0dfd00cd4a9f35643d6c800cf507ebb3a8d90200c929b2f9ca3bacc00c7391719704706400bf30990ee1996a7⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨475,90220,0xcbcc7fb64dc5bbb00cbd8a61becb3b640000000000000000000c94c164ed6c73da00c979e8b01f01f9a0000000000000000000c1ed7ad85d7749100c3fb44a6e06264a00d39c47546f38cfe00cf467da54b271aa00d31e558746a71a900cdb670d2c61a15100d15d4268c8b77e000cbe1186b7ae82d700cf64ddd6670a7e400c99862b5870d92b00cbef3105b5a2b0c00c56a10f2974e4a800c3c3ea5b5c759df00bb67d1df714a9790000000000000000000cbd4b3d94cc5d6d00cbe0eca624fab350000000000000000000c953c9a0292739a00c981dbc04215ecb0000000000000000000c306505f092bc8400c506ed1eab120e000d365a9c5c76e99200cf4b7b8fbbff5c100d1f3af1005f4eac00cdbd624e17036a000d131fa57829313600cbe96b7f6cd485100cf3ad144494c3a700c9a07e38ffe356600cbb942d77d69d7800c5740b62ac4385c00c393d4289f5a5a900bb69a4de6e722ee⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨538,91716,0xc92673c18b55f1a000000000000000000000000000000000000c5bf7dc9a1e864c000000000000000000000000000000000000bf9f69f7ac824fe00d10b5a9931a160900cba49ca555cfa7e00cf6da97125e852100cb161f8a12ff1f500cdb78df6ec100d300c92c7e3367c4db800cbbbeacc933990300c5f1488e28132ab00c92ee9fec3eeb6300c179eff17ea9e4400c10c9f5085204d000b77d42328dce1cb000000000000000000000000000000000000c92eaba165063ce000000000000000000000000000000000000c5cee1415e5bd59000000000000000000000000000000000000bfbbe6e822a2fd100cfd06a2f9d8573500cbaec8bcb69a2ef00cf3f68ce2df669200cb1d248b2c5be1000cd816209291175600c934ca46305a43900cb87b2618cff1fc00c7009f09c66a7f600c90daf9ae05002900c18b58f2a47286a00bfdc1bb6ce36e7400b786dcdbaf3ddf1⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨714,92634,0xd10098d6bcb9f7900c915c377bd57e9b00cf5afd601b8b3d000c76b64ef716a77d00cd99f7c7ce7ed8800c581afb9712156d00cb90eb05542a3a700c32f0449f43032d00c7fa3992bf05be000bd7ad42eb779c2e00bfb2c82f807ce0f00b385bbb7c815c19⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨1017,93694,0xc1a4944a94dab4200c1b23a28ce0163500c1bb30d4fe1486c00bf0a027d296435200bf34dbb150425b000bf4d45cb961a14200b764989acf0b02100b9726f7f7cbe38700b9e7b466748c52400c9b2f52e831e25400c55330c744a1c3d00c92222e391e370300c3b3d324869b68800c74f8a6be5a566200c1c14c2d5539ce400c53d69bbfdc4ed700bf5cc3e2e27b80600c179816739281e000bb17bcb89ad9ee900b96b6b7895235e900b133a319fb750c000c1a4944a94dab4200c1b23a28ce0163500c1bb30d4fe1486c00bf0a027d296435200bf34dbb150425b000bf4d45cb961a14200b764989acf0b02100b9726f7f7cbe38700b9e7b466748c52400c9b2f52e831e25400c55330c744a1c3d00c92222e391e370300c3b3d324869b68800c74f8a6be5a566200c1c14c2d5539ce400c53d69bbfdc4ed700bf5cc3e2e27b80600c179816739281e000bb17bcb89ad9ee900b96b6b7895235e900b133a319fb750c0⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨473,94480,0xbdf3b886fd48de300bf01539c2cafbd20000000000000000000bb4e794843a40bc00bb80620dd4a220c0000000000000000000b507fc84f33fa2d00b5f3784722b927200c7012f6f38c885700c18fb02d9949ad100c5548d41baafa9b00bffe18a4f07eb1700c388b92f742df0f00bf06870dd9b79f100c17a09145d444ee00bba19fbdaf7a40500bdebb4d4d8fbcb900b75ece5fd92ff5c00b5ca7d4e2af6f4400ad624362a51c3fa0000000000000000000bdf3b886fd48de300bf01539c2cafbd20000000000000000000bb4e794843a40bc00bb80620dd4a220c0000000000000000000b507fc84f33fa2d00b5f3784722b927200c7012f6f38c885700c18fb02d9949ad100c5548d41baafa9b00bffe18a4f07eb1700c388b92f742df0f00bf06870dd9b79f100c17a09145d444ee00bba19fbdaf7a40500bdebb4d4d8fbcb900b75ece5fd92ff5c00b5ca7d4e2af6f4400ad624362a51c3fa⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨547,94447,0xbb31893ccc2aecc000000000000000000000000000000000000b7bc8e2aca83639000000000000000000000000000000000000b1ae009d201767a00c32e5871bd069e500bdd5ef04bf5772e00c1912feed54691a00bd2ceb8887a4e8300bfd1aa17378971100bb3870416d0fcf500bdc5d7de490437f00b7f16745bf4c6dd00bb2ba336ed650f300b374ba73e6d039900b30979483b13bbd00a978f9328e50a7b000000000000000000000000000000000000bb31893ccc2aecc000000000000000000000000000000000000b7bc8e2aca83639000000000000000000000000000000000000b1ae009d201767a00c32e5871bd069e500bdd5ef04bf5772e00c1912feed54691a00bd2ceb8887a4e8300bfd1aa17378971100bb3870416d0fcf500bdc5d7de490437f00b7f16745bf4c6dd00bb2ba336ed650f300b374ba73e6d039900b30979483b13bbd00a978f9328e50a7b⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨672,94317,0xbf65772542ed47d00bb15f6aa4c78f0f00bddaa198b9e798200b96406fce8dab0800bd12b97fd0a16e300b76f4168bbd1d6800bb079e324eac48e00b51772e7bf7b2a600b74962a89b2400900af56e69001b817800af1b2982086c52500a55aa5b70b50849⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨359,109296,0xb53cf01e7459cc700b5484823f52e3d700b54fbb6b310d5c600b14ee7b450784f600b188328f6eaffe800b1a8d788e1c4c1960a94c060354ccfb900ab7be9a209511b800abfbb98b53164ee00bf1bdd67925bd0400b9656bfaa644bfc00bd4450f185d485c00b7883538547406500bb3ea6eee4e51a800b554ced5a9a853e00b7fe860d073d39600b1bd8e922c5aa7100b3fc7f4e2f0be1d00ad24f9337d1e48200ab7db5bac6f89f400a1d79e35f118982⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨288,107943,0xb1634594a10ce9300b16eedb2f2703ad0000000000000000000ad92d97ae99a53100add3ead9096baf20000000000000000000a70376fd5421a3f00a7f6515dcd8fced00bb2e9345108b1ac00b57bbea6a579e0700b95e2b1d4918cae00b3a68fe9718b7b400b75e82fe1b6858900b1770f64c4388ac00b523712133334c900adff4e8913ef6dc00b1427952e3fba5800a96712350e06f5800a7e155f5773277e009f1af246a91775e⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨306,106991,0xada07d33ae94f4c000000000000000000000000000000000000ab03bffa6964289000000000000000000000000000000000000a3a0f93aad95e2800b74e9b57a4ed35500b1a2a01629dabd100b58752b82ff9bba00afd79e7b2c84b9100b38e0aedfa65ec600adaab7858b96e4900b1522912639a30700ab255ad021da02a00ad803e96b12e30900a571f1f8c7ebefa00a51cd27a3958e7a009b31445a4d9cf8f⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨408,106562,0xb37da81c03bd2a600addace85349f44a00b1bfdb93b5a90fb00ad0c4feabb295e900afc7ff1b7fe53dc00a9e4834e9b3df2200ad7eb3967f2333b00a73ed71ab295c3300a99d26751e6372100a149a1425e9922900a122e16570c3dec009716037b3643ed1⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨297,107331,0xa5f4d2626fe2d9600a702fbc0a65978c00a7089d13b39e31e00a30bd52955f96fa00a338eb2cf7ee67800a3529ba86aba485609b0a653bd535634009d316e02219c7ea009d9778101858dff00afba49ba14c160a00ab0fa24b579ab1700af00e10976e4bc400a92f23a5b6e922700ad00c678516404100a70c730aa88e58900a9a0b74676dfd5100a362e8db907dd3100a5a2235294e09cb009dd5eafa47bd39d009d3cf1f349db5200093794e75fffdb3a⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨262,108043,0xa31f64608eef3d500a3287401538055f00000000000000000009f46b394edf7ccf009f7a3fdfdee6fe1000000000000000000097a89bff2384958009997ab97996c01500abf74d9f58ffb6600a7320ebda96c7d000ab22ebab9f2a98100a55463875d5dbc000a923506abacba6100a32ec51af516bce00a5e4026678ba906009f9c9cc4609298700a30b952938764bb009b223001d424c9e009994b36831f8fcd008fd07edfbafb14e⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨279,107971,0x9f56423eadd616a0000000000000000000000000000000000009ba9a2be32ca9140000000000000000000000000000000000009558d69f352996600a9206e3730e496100a35cad9e0ab088100a74e547e1ca097200a18587bbf7ea6ed00a551894daeef0d0009f5e62d31c4ffcb00a31cb1e9ac7e322009bdf43d1ef6ba71009f41dea59b2357600972ea4a098c51c90095e64193ad7d227008bfb7fae7e844ed⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,107934,0xa550047fa6a7fd4009f938c625a4560a00a3856dbb883c637009dc2a8cfc4bbc3600a1882862f4b90c5009b9311208a7e4d3009f45ed6a856580a00990796658312c5a009b5dc5901f515af0093123974fd57e7a0091f66d26b7198e00087b28fa290fac88⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,108562,0x97a9c7a4c7a7cb10097b76f452198f320097c08c134a091910093cef80847124be00950b6f46d032bdf00951fc211e703b81008bd0f86ab02ea87008f123d5bbb279a5008f616623854101a00a1859d577f89566009bd2d00f19708ad009fbfa994dd3d245009b01c0bda1f251c009dbbe2979fab36f0097c694ee9d268f3009b6630b6908546a00952c87c5c768a030097696f530643363008f939afb8bc84ed008df98dba88048eb008539760a31af13c⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,108832,0x93dce39e6053a800093ebb2be908bfac0000000000000000000910e0d01574199b00913833d5d4ea4cd0000000000000000000890d11da1d39e1f008b42bbf87e74b64009dae3872fabe0000099010c5a21fd862009bed2598081098700971b89a37dd2d490099ea788805f15920093f5de965d87f5c009794c77572331c9009153d7e2ffd48080093bbae3e1d5d8ae008bd0650aadf93980089a63c6b3cbf238007bce327acee3f3d⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,108588,0x9109cfe30533d4a0000000000000000000000000000000000008d3e0b960d3766a0000000000000000000000000000000000008520ced0e487b5b0099cf878139586b6009514e0f918bb39d00990a6de2578b4f00093329e375eeb32500970a434ef5d169300911051f80708d9c0093b9c27a6ccde7d008d69bb70653dc9a008fdd0cdeaa925c60087837d3e2545b1e00815ec13c0fdf799007507bc41de93004⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,108770,0x95f331b2f0c98f8009129f47928b202d00951da77c3ddc3ca008f47cfb36d3f60d009319a03817e672f008d1c764be8d54b7008fc0b5f4e6ecf8e0089561f611cc6988008ba820945b38459008151fd0b06308750077feb9eff51969f00000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,110502,0x87e853b0a1f67e900890150d301cec77008908c33804fc10000837f393542f2bee0083f3ca0f6dcff5700851696a2ba7163d0077a1a1f4a8cf4a4007bfeb3b5199d995007d5d91964783a6d0093055c491e63e1c008d35e9f0b9b8a3a00912468e9e20fce2008b4b3d8f68934b4008f1336c6fbb082900890dd6328a07c2a008b8f63219bc8d24008528b73c3ff285f008721a0c93405cfd007d954504c92d7410000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,113042,0x83c1fb4565bc36b0083d8b60f660873f00000000000000000007f546d676f46985007fc2c05e7a948300000000000000000000733a941fc6389120079074f59d5b9bc4008f00376e81c80fd00892cde7b22ec0cd008d17855f0b4b89b00873893ea7e7c4ef0089fd9af8a44e58d0083e7c80c5d68be60087697eda8866e370081035c9b82d7c6b00831e68decc2e0890079a1e6bf30dd3170000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,114890,0x7fa11ae713dab890000000000000000000000000000000000007b5b521a1f0da0a0000000000000000000000000000000000006f446235e1ab6420089dd88fe685e1d80085166a365f26b75008900405a0a2315800831c4643d66c2dc0085cb1be5032fca0007fb2239fa96bf53008342e3eead8d27b007bbd38529fb5913007f0c15a272b7f2b00753ac7f0c5f0ed40000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,116156,0x85af09fdf157d58007ff436730d17ac50083c90430ad9f8e2007df7c41fd080b3f00819225ec619135e007b767c36c525e3d007f11a3da057056900775501698a8e7460079a4356290db30e006b83cb0e6219bcc0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 533188200629965762372427850554191536033278970546473118825462179

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R29K1N49
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
