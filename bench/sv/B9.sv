// B9 — see ../SPEC.md
class C; rand bit [31:0] addr;
  constraint c { addr % 4096 == 0; addr inside { [32'h10000000:32'h1FFFFFFF], [32'h80000000:32'h8FFFFFFF] }; } endclass
module tb;

  initial begin
    C o = new;
    int n = 0, fail = 0, ok = 0;
    real acc = 0; int hist [4] = '{0, 0, 0, 0};
    void'($value$plusargs("n=%d", n));
    o.srandom(12345);
    for (int k = 0; k < n; k++) begin
      if (!o.randomize() || !(o.addr % 4096 == 0 && ((o.addr >= 32'h10000000 && o.addr <= 32'h1FFFFFFF) || (o.addr >= 32'h80000000 && o.addr <= 32'h8FFFFFFF)))) begin fail++; continue; end
      ok++; acc += real'((o.addr < 32'h80000000));
      if (real'((o.addr < 32'h80000000)) < 4) hist[int'((o.addr < 32'h80000000))]++;
    end
    $display("RESULT n=%0d fail=%0d ok=%0d mean=%f h0=%0d h1=%0d h2=%0d h3=%0d", n, fail, ok, ok ? acc / ok : 0.0, hist[0], hist[1], hist[2], hist[3]);
    $finish;
  end
endmodule
